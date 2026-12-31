#!/usr/bin/env node
// Independently enumerate four class counts and all feasible pairs. Count
// missing classes on a best basis as a check on the deficiency formula.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape} from './verify_barrel.mjs';
import {variations} from './verify_axes.mjs';
import {boxes} from './verify_boxes.mjs';
import {simplify,weight,actual} from './product_rows.mjs';
import {charge} from './monitor.mjs';
import {compress} from './verify_diagram_set.mjs';
import {partsOf,project,retract,rowsOf} from './verify_cofactors.mjs';

function need(b){if(!b) throw Error('invalid joint hit certificate');}
const index=(i,n)=>Number.isInteger(i)&&i>=0&&i<n;
const num=v=>v.reduce((a,b)=>2n*a+BigInt(b),0n);
const twice=r=>r.map(x=>2n*x);

export function classify(m,p,xs,view,fold=false) {
  const {ret,live,data}=project(m,p[0],xs,view);
  const sol=p.slice(1).map(t=>{
    const [v,h,b]=compute(m,t,xs,null,256,fold);
    need(v.length===ret.length);
    const ok=m.and(live,m.and(h,b)),same=m.and(ok,m.eq(v,ret));
    return {v,ok,same,miss:m.and(live,m.neg(same))};
  });
  const [s,e,c]=sol;
  need(e.same===e.ok && c.ok===m.and(s.ok,e.ok));
  need(m.and(c.ok,m.eq(c.v,s.v))===c.ok);
  need(c.miss===m.apply(2,s.miss,e.miss));
  const classes=[];
  for(const b of [e.same,e.miss])for(const a of [s.same,s.miss])classes.push(m.and(a,b));
  return {classes,invalid:m.and(live,m.neg(s.ok)),data};
}

// Send assignment counts down the diagram from large to small node IDs.
// A child precedes its parent. An omitted variable gives two choices.
export function reach(m,root,n,fixed) {
  if(root<2)return root?1n<<BigInt(n-fixed):0n;
  const mass=new Map([[root,1n<<BigInt(m.vars[root]-fixed)]]);
  for(let i=root;i>1;--i) {
    const v=mass.get(i);
    if(!v)continue;
    for(const j of [m.low[i],m.high[i]]) {
      const gap=(j<2?n:m.vars[j])-m.vars[i]-1;
      mass.set(j,(mass.get(j)||0n)+(v<<BigInt(gap)));
    }
  }
  return mass.get(1)||0n;
}

export function attainable(k,rank) {
  need(index(k,257)&&k);
  const seen=new Set();
  let pairs=0,patterns=0,balanced=-1,repair=5;
  for(let x=0;x<=rank[1];x++) for(let y=0;y<=rank[2]&&x+y<=rank[3];y++) {
    const start=Math.max(0,k-x-y-rank[8]);
    const limit=Math.min(rank[4],k-x-y,rank[5]-x,rank[6]-y,rank[7]-x-y);
    for(let z=start;z<=limit;z++){
      const t=k-x-y-z;
      if(x+t>rank[9]||y+t>rank[10]||x+y+t>rank[11]||z+t>rank[12]||
         x+z+t>rank[13]||y+z+t>rank[14])continue;
      patterns++;
      const key=(y+t)*(k+1)+z+t;
      if(!seen.has(key)){seen.add(key);pairs++;}
      balanced=Math.max(balanced,Math.min(y,z)+t);
      let lost=0;
      [x,y,z,t].forEach((v,i)=>{if(!v&&rank[1<<i])lost++;});
      repair=Math.min(repair,lost);
    }
  }
  need(patterns>0);
  return {pairs,patterns,balanced,repair};
}

function calculate(bag,w,counts) {
  const flat=bag.flat();
  need(flat.length>0);
  const {size:volume,chosen}=compress(flat,w);
  const k=chosen.length,ranks=[],extra=[];
  const twiceVol=compress(flat.map(twice),w).size;
  need(k===volume-twiceVol);
  for(let s=0;s<16;s++) {
    const rows=bag.flatMap((g,j)=>(s>>j)&1?g:g.map(twice));
    ranks.push(compress(rows,w).size-twiceVol);
  }
  // The three appended coordinates are the two hits and their union.
  for(const bits of [[1],[2],[3],[1,2],[1,2,3]]) {
    const m=bag.flatMap((g,j)=>g.map(r=>r.concat(bits.map(a=>BigInt((a&j)!==0)))));
    extra.push(compress(m,w).size-compress(m.map(twice),w).size-k);
  }
  return {w,k,volume,ranks,counts:counts.map(String),extra,...attainable(k,ranks),...charge(bag,k,w,ranks,extra[4])};
}


function rescale(ps,w,proof) {
  const [tag,index_,at]=proof;
  need(tag==='unit'&&proof.length===3&&w>=2&&index(at,2)&&index(index_,ps[0].widths.length));
  need(ps[0].widths[index_]===w);
  const variable='%a'+index_,wire=at?'%t0':variable;
  let factor=null;
  return ps.map(p=>{
    if(at) {
      const [name,z,terms,f,d]=p.ops[0];
      need(name==='shl'&&z===w&&!f.length&&d===0&&terms[0]===variable&&terms.length===2);
      need(num(parseNumber(terms[1],w))<BigInt(w));
    }
    const [op,n,args,flags,dest]=p.ops[at];
    need(op==='mul'&&n===w&&args.length===2&&args.includes(wire)&&!flags.length&&dest===0);
    const i=args[0]===wire?1:0;
    const v=num(parseNumber(args[i],w));
    need(v%2n===1n&&(factor===null||v===factor));factor=v;
    const priv=new Set([variable,wire]);
    need(!priv.has(p.ret[1]) && p.ops.slice(at+1).every(t=>t[2].every(s=>!priv.has(s))));
    const a=args.slice();a[i]='1';
    const ops=p.ops.slice();ops[at]=[op,n,a,flags,dest];
    return {...p,ops};
  });
}

function axes(m,ps,xs,w,view,change) {
  const [tag,pivot,count,offsets]=change;
  const n=xs.length;
  need(n>=3&&n<=9&&tag==='axes'&&change.length===4&&index(pivot,n)&&index(count,n)&&count!==pivot);
  need(xs.every(x=>x.length===w));
  need(Array.isArray(offsets)&&offsets.length===2**(n-2)&&offsets[0]==='0');
  const traces=ps.map((p,j)=>project(m,p,xs,j?'all':view));
  const mask=(1n<<BigInt(w))-1n;
  return offsets.map((word,s)=>{
    let bit=0;
    const start=xs.map((_,i)=>{
      if(i===pivot)return {bits:null,diff:num(parseNumber(word,w))};
      if(i===count)return {bits:null,diff:0n};
      const r=(s>>bit++)&1?mask:0n;
      return {bits:[0n,r],diff:r};
    });
    const delta=ps.map((p,i)=>variations(m,w,start,p,i?'all':view,traces[i]));
    need(delta.every(t=>t.value===delta[0].value));
    return [0n,...start.map(z=>z.diff),...delta[0].row];
  }).slice(1);
}


function shrink(origin,signals) {
  const fresh=new Binary(),memo=new Map([[0,0],[1,1]]);
  function translate(root) {
    if(!memo.has(root))
      memo.set(root,fresh.branch(origin.vars[root],translate(origin.low[root]),translate(origin.high[root])));
    return memo.get(root);
  }
  return [fresh,signals.map(v=>v.map(translate))];
}

function pieces(m,root,signals,choose,n,w,stats,bag) {
  const [local,[single,word,...cols]]=shrink(m,[[root],choose,...signals]);
  for(const g of partsOf(local,single[0],word)) {
    const [dd,[guard,...view]]=local.vars.length<290000
      ?[local,[[g],...cols]]:shrink(local,[[g],...cols]);
    const r=rowsOf(dd,retract(dd,guard[0],view),n);
    const keep=compress(r.rows,w).chosen;
    stats.cells++;
    stats.probes+=r.stats.probes;
    stats.nodes=Math.max(stats.nodes,dd.vars.length);
    for(const j of keep)bag.push(r.rows[j]);
  }
  stats.nodes=Math.max(stats.nodes,local.vars.length);
}

// Retain the transitive data dependencies of *all* shift distances.
// All operations are type checked first, including those later discarded.
function domainOnly(p) {
  compute(new Binary(),p,p.widths.map(n=>Array(n).fill(0)));
  const keep=new Set();
  function mark(term) {
    if(!term.startsWith('%t')||keep.has(term))return;
    keep.add(term);
    p.ops[Number(term.slice(2))][2].forEach(mark);
  }
  const shift=op=>['ashr','lshr','shl'].includes(op);
  for(const [op,,args,f] of p.ops) {
    need(f.length===0);
    if(shift(op))mark(args[1]);
  }
  const ops=p.ops.map((item,i)=>{
    if(keep.has('%t'+i))return item;
    const [op,n,args]=item;
    return shift(op)?[op,n,['0',args[1]],[],0]:['or',1,['0','0'],[],0];
  });
  return {...p,ops,ret:[1,'0']};
}

export function audit(msg,visit=null) {
  need(shape(msg,'programs,proof,view'));
  const {programs:ps,view,proof:c}=msg;
  need(Array.isArray(ps)&&ps.length===4&&shape(c,'balanced,cover,fiber,order,split,transform'));
  const ns=ps[0].widths;
  need(Array.isArray(ns)&&ns.length&&ns.length<=12&&ns.every(x=>index(x,65)&&x));
  let w=Math.max(...ns);
  for(const p of ps){
    need(shape(p,'ops,ret,widths')&&Array.isArray(p.ops)&&p.ops.length<=256);
    need(Array.isArray(p.widths)&&p.widths.length===ns.length&&ns.every((x,j)=>p.widths[j]===x));
    const b=Math.max(...ns,...p.ops.flatMap(t=>[t[1],t[4]]));
    if(p===ps[0])w=b;
    need(b<=w);
  }
  const n=ns.reduce((x,y)=>x+y);
  need(index(w,65)&&w&&Array.isArray(c.order)&&c.order.length===n&&index(c.split,Math.min(n,6)+1));
  need(Array.isArray(c.transform));
  const change=c.transform,context=change[0]==='axes';
  if(context) need(!c.split);
  const limited=change.length===1&&change[0]==='guard'?domainOnly(ps[0]):null;
  const partition=change[0]==='boxes';
  const lift=change.length===1&&change[0]==='product'?simplify(ps,view,w):null;
  if(lift)need(c.order.slice(0,c.split).every(t=>t[0]===ns.length-1));
  const modified=lift?lift.out:change.length&&!context&&!limited&&!partition?rescale(ps,w,change):ps;
  let more=[];
  const bag=[[],[],[],[]],counts=Array(5).fill(0n),stats={nodes:0,probes:0,cells:0};
  for(let f=0;f<2**c.split;f++) {
    let m=new Binary(),xs=ns.map(z=>Array(z).fill(null));
    c.order.forEach((t,j)=>{
      need(Array.isArray(t)&&t.length===2);
      const [i,b]=t;
      need(index(i,ns.length)&&index(b,ns[i]));
      const pos=ns[i]-1-b;
      need(xs[i][pos]===null);
      xs[i][pos]=j<c.split?(f>>j)&1:m.branch(j,0,1);
    });
    if(partition) {
      need(c.split===0&&c.fiber===-1);
      boxes(ps,view,change,w,bag,counts,stats);
      break;
    }
    if(context){
      xs.forEach((x,i)=>{if(i!==change[1]&&i!==change[2])x.fill(0);});
      more=axes(m,ps,xs,w,view,change);
    }
    let live=1;
    if(limited){
      live=compute(m,limited,xs)[1];
      stats.nodes=Math.max(stats.nodes,m.vars.length);
      if(!live)continue;
      xs=retract(m,live,xs);
    }
    let {classes,invalid,data}=classify(m,modified,xs,'all',true);
    if(limited) {
      classes=classes.map(r=>m.and(r,live));
      invalid=m.and(invalid,live);
    }
    counts[4]+=lift&&!lift.unit?weight(m,invalid,xs,n,c.split,reach):reach(m,invalid,n,c.split);
    if(view!=='all'){
      stats.nodes=Math.max(stats.nodes,m.vars.length);
      [m,[classes,...xs]]=shrink(m,[classes,...xs]);
      data=project(m,modified[0],xs,view).data;
    }
    need(Number.isInteger(c.fiber)&&c.fiber>=-1&&c.fiber<data.length);
    const choose=c.fiber>=0?data[c.fiber]:[];
    for(const [i,root] of classes.entries()) {
      if(!root) continue;
      counts[i]+=lift&&!lift.unit?weight(m,root,xs,n,c.split,reach):reach(m,root,n,c.split);
      pieces(m,root,[[1],...xs,...data],choose,n,w,stats,bag[i]);
    }
    stats.nodes=Math.max(stats.nodes,m.vars.length);
  }
  let pool=bag.map(g=>g.length?compress(g,w).chosen.map(i=>g[i]):[]);
  for(const g of pool) if(g.length) {
    const origin=g[g.length-1];
    for(const d of more){
      need(d.length===origin.length);
      g.push(origin.map((x,i)=>BigInt.asUintN(w,x+d[i])));
    }
  }
  if(lift)pool=actual(pool,ps,view,w,lift,classify);
  const result=calculate(pool,w,counts);
  if(visit)visit(pool,result);
  for(const name of ['balanced','cover']) {
    const points=c[name],hits=Array(4).fill(0);
    need(Array.isArray(points)&&points.length===result.k+(name==='cover'?result.repair:0));
    need(new Set(points.map(v=>v.join(','))).size===points.length);
    const rows=points.map(p=>{
      need(Array.isArray(p)&&p.length===ns.length);
      const xs=p.map((t,i)=>parseNumber(t,ns[i]));
      const {classes,data}=classify(new Binary(),ps,xs,view);
      need(classes.includes(1));
      hits[classes.indexOf(1)]++;
      return [1n,...xs.map(num),...data.map(num)];
    });
    need(compress(rows,w).size===result.volume);
    if(name==='cover')need(hits.every((v,i)=>!!v===!!counts[i]));
    else need(Math.min(hits[1],hits[2])+hits[3]===result.balanced);
  }
  return {result,stats};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href)
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch{console.log("REJECTED");}
  }
