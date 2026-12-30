// Local checking for verify_trace. Treat every omitted value as an
// independent word, shared across runs only under the frontier check below.
import {Narrow, compute} from './verify_barrel.mjs';

function need(x) {
  if (!x) throw new Error('bad local trace obligation');
}

// Propagate unsigned bounds backwards through zero extensions of count
// operands, then evaluate an upper bound on source words in program order.
function bounds(p) {
  const lim=new Map(), value=new Map();
  const min=(a,b)=>a<b?a:b;
  const cap=(x,b)=>lim.set(x,min(lim.get(x)??b,b));
  for (let i=p.ops.length-1;i>=0;i--) {
    const [op,n,xs]=p.ops[i];
    if (['shl','lshr','ashr'].includes(op)) cap(xs[1],BigInt(n-1));
    if (op==='zext' && lim.has('%t'+i)) cap(xs[0],lim.get('%t'+i));
  }
  const set=(k,x)=>value.set(k,min(x,lim.get(k)??x));
  function get(k) { return value.get(k)??BigInt(k); }
  p.widths.forEach((n,i)=>set('%a'+i,(1n<<BigInt(n))-1n));
  p.ops.forEach(([op,n,[x,y,z],,to],i)=>{
    let top=(1n<<BigInt(to||n))-1n;
    if (op==='and') top=min(get(x),get(y));
    if (op==='zext' || op==='trunc') top=min(top,get(x));
    if (op==='add') top=min(top,get(x)+get(y));
    if (op==='mul') top=min(top,get(x)*get(y));
    if (op==='lshr') top=get(x)>>(y.startsWith('%')?0n:get(y));
    if (op==='smax' && min(get(x),get(y))<(1n<<BigInt(n-1))) top=(1n<<BigInt(n-1))-1n;
    if (op==='select') top=get(y)>get(z)?get(y):get(z);
    set('%t'+i,top);
  });
  return get;
}

function affine(p,w,column) {
  // Work from the latest name with a nonzero coefficient downwards.
  const coeff=new Map(),bound=bounds(p);
  const add=(name,q)=>{
    if (!name.startsWith('%')) {
      q*=BigInt(name);
      name='1';
    }
    const next=BigInt.asUintN(w,(coeff.get(name)??0n)+q);
    if (next!==0n) coeff.set(name,next);
    else coeff.delete(name);
  };
  const a=p.widths.length;
  column.forEach((q,k)=>add(k===0?'1':k<=a?'%a'+(k-1):'%t'+(k-a-1),q));
  for (let i=p.ops.length-1;i>=0;i--) {
    const v='%t'+i;
    if (!coeff.has(v)) continue;
    const q=coeff.get(v);
    coeff.delete(v);
    const [op,n,[x,y],fs,dest]=p.ops[i];
    const needBits=w-(q&-q).toString(2).length+1;
    const enough=needBits<=n || fs.includes('nuw') ||
      (op==='add' && bound(x)+bound(y)<(1n<<BigInt(n)));
    if (op==='zext' || (op==='trunc' && (needBits<=dest || bound(x)<(1n<<BigInt(dest))))) add(x,q);
    else if (op==='and' && !y.startsWith('%') &&
             BigInt.asUintN(needBits,BigInt(y))===(1n<<BigInt(needBits))-1n) add(x,q);
    else if ((['add','sub'].includes(op) && enough) ||
             (op==='or' && fs.includes('disjoint'))) {
      add(x,q);
      add(y,op==='sub'?-q:q);
    } else if (op==='xor' && y===((1n<<BigInt(n))-1n).toString()) {
      add('1',BigInt(y)*q);
      add(x,-q);
    } else if (op==='mul' && enough && !y.startsWith('%')) add(x,q*BigInt(y));
    else if (op==='mul' && x===y && needBits===1) add(x,q);
    else if (op==='shl' && enough && !y.startsWith('%') && BigInt(y)<n) add(x,q<<BigInt(y));
    else return false;
  }
  return coeff.size===0;
}

function simple(p,j,w,kind,col) {
  if (kind==='base') return affine(p,w,col);
  if (kind!=='extension' && kind!=='safe') return false;
  const [,n,[x,count]]=p.ops[j];
  const get=bounds(p);
  const same=get(x)<(1n<<BigInt(n-1)) || get(count)===0n;
  if (kind==='safe') return same;
  const q=col.slice(), weight=q.pop();
  const low=BigInt(n)-(get(count)<n?get(count):BigInt(n-1));
  if (!same && BigInt.asUintN(w,weight<<low)!==0n) return false;
  const i=1+p.widths.length+j;
  q[i]=BigInt.asUintN(w,q[i]+weight);
  return affine(p,w,q);
}

// Rename the retained instructions and turn each omitted result into a
// new input. Mark independent words feeding the retained shifts.
function project(p,m,keep,mode,rotate,offset) {
  const index=new Map(),deps=new Map(),front=new Set();
  const ns=[];
  function parameter(x,n) {
    index.set(x,'%a'+ns.length);
    deps.set(x,[ns.length]);
    ns.push(n);
  }
  p.widths.forEach((n,i)=>parameter('%a'+i,n));
  const ops=[], boundary=new Set();
  for (let i=0;i<p.ops.length;i++) {
    const [k,n,args,fs,to]=p.ops[i], v='%t'+i;
    if (!keep.has(i)) {
      for (const a of args) if (a.startsWith('%t')) boundary.add(a);
      parameter(v,to||n);
    } else {
      if ((mode===1 || mode===2) && ['shl','lshr','ashr'].includes(k)) {
        for (const j of deps.get(args[1])??[]) front.add(j);
      }
      deps.set(v,Array.from(new Set(args.flatMap(x=>deps.get(x)??[]))));
      index.set(v,'%t'+ops.length);
      ops.push([k,n,args.map(x=>index.get(x)??x),fs,to]);
    }
  }
  const values=ns.map(n=>Array(n).fill(null));
  let rank=0;
  for (const priority of [true,false]) {
    for (let b=0;b<64;b++) {
      const bit=mode>=2?63-b:b;
      ns.forEach((n,i)=>{
        if (front.has(i)!==priority || bit>=n) return;
        const k=(!priority && index.get(rotate)==='%a'+i) ? (bit+offset)%n : bit;
        values[i][n-k-1]=m.branch(rank++,0,1);
      });
    }
  }
  const [n,r]=p.ret;
  const small={widths:ns,ops,ret:[n,index.get(r)??r]};
  return {small,values,index,boundary};
}

function single(p,j,w,kind,col,plan,algebra,answer) {
  need(Array.isArray(plan) && plan.length===2);
  const [mode,steps]=plan;
  need(Number.isInteger(mode) && mode>=0 && mode<=8 && Array.isArray(steps));
  if (mode===4) {
    need(steps.length===0 && simple(p,j,w,kind,col));
    return;
  }
  need(steps.every((x,i)=>Number.isInteger(x) && x>=0 && x<p.ops.length && (!i || x>steps[i-1])));
  const site=steps.indexOf(j);
  need(kind==='base' || site!==-1);
  if (mode<4) {
    part(p,j,w,kind,col,steps,site,mode,algebra,answer,null);
  } else {
    need(site>=0 && p.ops[j][2][1].startsWith('%'));
    for (let u=p.ops[j][1]-1;u>=0;u--) {
      part(p,j,w,kind,col,steps,site,mode-5,algebra,answer,u);
    }
  }
}

function part(p,j,w,kind,col,steps,site,mode,algebra,answer,u) {
  const m=new Narrow();
  const [x,count]=p.ops[j][2];
  const {small,values,index,boundary}=project(p,m,new Set(steps),mode,u===null?null:x,u);
  if (u!==null) {
    let y=small.ops[site][2][1];
    while (y.startsWith('%t')) {
      const [k,,[v]]=small.ops[Number(y.slice(2))];
      if (k!=='zext') break;
      y=v;
    }
    if (y.startsWith('%a')) {
      const pos=Number(y.slice(2));
      const width=values[pos].length;
      values[pos]=values[pos].map((_,i)=>Math.floor(u / 2**(width-1-i))%2);
    }
    small.ops[site][2][1]=String(u);
  }
  const left=[],right=[];
  const [s,d,g]=compute(m,small,values,left);
  let live=m.and(d,g);
  const lookup=(log,name)=>{
    const z=index.get(name);
    return (z[1]==='a'?values:log)[Number(z.slice(2))];
  };
  if (u!==null) {
    const v=lookup(left,count);
    v.forEach((bit,i)=>{
      const y=Math.floor(u / 2**(v.length-1-i))%2;
      live=m.and(live,y?bit:m.neg(bit));
    });
  }
  let guard=live;
  if (kind!=='base') {
    const changed=small.ops.map((op,i)=>i===site ? ['ashr',...op.slice(1)] : op);
    // Later target operations do not constrain the observed word.
    if (kind==='extension') {
      compute(m,{ops:changed.slice(0,site+1),ret:[changed[site][1],'%t'+site]},values,right);
    } else {
      const [t,e,h]=compute(m,{...small,ops:changed},values,right);
      let uncertain=0;
      for (const x of boundary) {
        const l=lookup(left,x), r=lookup(right,x);
        if (l!==r) uncertain=m.or(uncertain,m.neg(m.eq(l,r)));
      }
      const ok=m.all([e,h,m.eq(s,t)]);
      guard=m.and(live,m.or(uncertain,kind==='pass'?ok:m.neg(ok)));
    }
  }
  if (kind==='safe') need(guard===0);
  else {
    const words=[[1],...values.slice(0,p.widths.length),...p.ops.map((_,i)=>lookup(left,'%t'+i))];
    if (kind==='extension') words.push(right[site]);
    algebra(m,w,answer)(guard,words,[col]);
  }
  answer.nodes=Math.max(answer.nodes,m.vars.length);
}

export function local(p,j,c,w,base,next,pass,fail,algebra,answer) {
  need(Array.isArray(c.cuts));
  let i=0;
  for (const [kind,list] of [['base',base],['extension',next],
                            ['pass',pass?.normals??[]],['fail',fail?.normals??[]],
                            ['safe',pass?[]:[null]]]) {
    for (const col of list) single(p,j,w,kind,col,c.cuts[i++],algebra,answer);
  }
  need(i===c.cuts.length);
}
