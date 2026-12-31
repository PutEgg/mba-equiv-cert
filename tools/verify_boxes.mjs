// The second checker uses far vertices, not polynomial expansion. A
// separately affine real function attains both extrema at vertices.
// Every accepted word is also proved integer-valued throughout the box.
import {parseNumber} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';

function need(b){if(!b)throw Error("box proof failed");}
const width=n=>Number.isInteger(n)&&n>=1&&n<=64;
const two=n=>1n<<BigInt(n);
const zip=(a,b,f)=>a.map((v,i)=>f(v,b[i]));
const add=(x,y)=>x+y,sub=(x,y)=>x-y,times=(x,y)=>x*y;
function uniform(v){need(v.every(t=>t===v[0]));return v[0];}

function* split(limits,cuts) {
  // Successively bisect closed integer intervals at proposed boundaries.
  if(!cuts.length){yield limits;return;}
  const [[i,p],...rest]=cuts,[a,b]=limits[i];
  if(a<p&&p<=b) {
    const left=limits.slice(),right=limits.slice();
    left[i]=[a,p-1n];right[i]=[p,b];
    yield* split(left,rest);
    yield* split(right,rest);
  } else yield* split(limits,rest);
}

function* grid(n,adjust,focus,other) {
  const end=two(n)-1n;
  yield [null,[[0n,end],[0n,end],[0n,end],[BigInt(n),end]]];
  for(let d=1n,c=0;c<n;c++,d*=2n) {
    const q=two(n-c);
    const box=[[0n,q-1n],[0n,q-1n],[0n,q-1n],[0n,d-1n],[0n,d-1n],[0n,d-1n]];
    const cuts=[[focus,q/2n],[3+focus,1n]];
    if(other>=0)cuts.push([other,1n]);
    if(adjust>=0)cuts.push([adjust,1n]);
    for(const sub of split(box,cuts)) {
      if(adjust<0||sub[adjust][0]!==0n)yield [c,sub];
      else for(const small of split(sub,[[adjust+3,d-1n]]))yield [c,small];
    }
  }
}

function supports(v) {
  let mask=0;
  for(let b=1;b<v.length;b*=2)
    if(v.some((x,i)=>x!==v[i^b]))mask|=b;
  return mask;
}

function wrap(v,n) {
  uniform(v.map(x=>x>>BigInt(n)));
  return v.map(x=>BigInt.asUintN(n,x));
}

// Turn values at distant vertices into mixed finite differences at a
// unit step. Each division must be exact, even after earlier dimensions.
// The inverse Boolean transform gives adjacent *actual* evaluations.
function newton(v,spans,values=false) {
  const out=v.slice();
  for(let j=0;j<spans.length;j++) {
    const t=1<<j;
    for(let i=0;i<v.length;i++)if(i&t) {
      const a=out[i]-out[i-t];
      need(a%spans[j]===0n);
      out[i]=a/spans[j];
    }
  }
  if(values)for(let t=1;t<v.length;t*=2)
    for(let i=0;i<v.length;i++)if(i&t)out[i]+=out[i-t];
  return out;
}

function vertices(n,c,box,adjust) {
  const spans=box.filter(([x,y])=>x<y).map(([x,y])=>y-x);
  const fill=v=>Array(1<<spans.length).fill(v);
  let next=1;
  const coords=box.map(([lo,hi])=>{
    const delta=next;
    if(lo!==hi)next*=2;
    return fill(lo).map((v,i)=>i&delta?hi:v);
  });
  const args=coords.slice(0,4);
  if(c!==null) {
    for(let i=0;i<3;i++)
      args[i]=wrap(zip(coords[i],coords[3+i],(q,r)=>q*two(c)+r+(adjust===i?1n-two(c):0n)),n);
    args[3]=fill(BigInt(c));
  }
  return {args,spans,fill};
}

// Equality of vertices proves equality throughout. Disequality requires
// a separating sign throughout, not just different values at each corner.
function equal(a,b) {
  const diff=zip(a,b,sub);
  if(diff.every(t=>t===0n))return true;
  need(diff.every(t=>t>0n)||diff.every(t=>t<0n));
  return false;
}

function run(p,{args,spans,fill},view) {
  const env=new Map(args.map((x,i)=>['%a'+i,[p.widths[i],x]]));
  let valid=true;
  const trace=[];
  function read(key,width_) {
    need(width(width_)&&typeof key==='string');
    if(!env.has(key)){
      parseNumber(key,width_);
      return fill(BigInt(key));
    }
    const [w,values]=env.get(key);
    need(width_===w);
    return values;
  }
  for(const [i,item] of p.ops.entries()) {
    need(Array.isArray(item)&&item.length===5);
    const [op,n,x,f,to]=item;
    need(Array.isArray(f)&&!f.length&&Array.isArray(x));
    need(x.length===(op==='zext'?1:op==='select'?3:2));
    const a=read(x[0],op==='select'?1:n);
    const b=x.length>1?read(x[1],n):null;
    let v;
    if(op==='zext'){
      need(width(to)&&to>n);
      v=a;
    }else if(['cmp_ne','cmp_eq','cmp_ult'].includes(op)) {
      need(to===1);
      const yes=op==='cmp_ult'?uniform(zip(a,b,(l,r)=>l<r)):equal(a,b)===(op==='cmp_eq');
      v=fill(BigInt(yes));
    }else {
      need(to===0);
      if(op==='select'){
        const alt=read(x[2],n);
        v=uniform(a)?b:alt;
      }else if(['and','or','xor'].includes(op)){
        need(n===1);
        const l=uniform(a),r=uniform(b);
        v=fill(op==='and'?l&r:op==='or'?l|r:l^r);
      }else if(['add','sub','mul'].includes(op)) {
        if(op==='mul')need(!(supports(a)&supports(b)));
        v=wrap(zip(a,b,op==='add'?add:op==='sub'?sub:times),n);
      }else {
        need(['shl','lshr','ashr'].includes(op));
        const count=uniform(b);
        if(count>=BigInt(n)) {
          valid=false;
          v=fill(0n);
        }else if(op==='shl'){
          v=wrap(a.map(t=>t<<count),n);
        }else {
          const high=op==='ashr'&&count>0n&&uniform(a.map(t=>t>=two(n-1)));
          v=a.map(t=>t>>count);
          // The interpolant is integral. Its error times the divisor
          // lies in [0,2^count-1] at all vertices and hence everywhere.
          newton(v,spans);
          if(high)v=v.map(t=>t+two(n)-(two(n)>>count));
        }
      }
    }
    trace.push(v);
    env.set('%t'+i,[to||n,v]);
  }
  need(Array.isArray(p.ret)&&p.ret.length===2);
  const out=read(p.ret[1],p.ret[0]);
  if(view==='all')return {valid,out,obs:trace};
  need(Array.isArray(view)&&view.length<=256);
  const obs=[out];
  for(const e of view){
    need(Array.isArray(e)&&e.length===4);
    const [here,n,t,live]=e;
    const active=uniform(read(here,1))&uniform(read(live,1));
    const raw=read(t,n);
    obs.push(fill(active),active?raw:fill(0n));
  }
  return {valid,out,obs};
}

export function boxes(ps,view,change,w,bag,counts,stats) {
  need(change.length===4&&change.slice(1).every(i=>Number.isInteger(i)&&i>=-1&&i<=2));
  const [,bias,idx,other]=change;
  const n=ps[0].widths[0];
  need(idx>=0&&n>=2&&ps[0].widths.length===4&&ps[0].widths.every(v=>v===n));
  need(ps.every(p=>p.ret[0]===ps[0].ret[0]));
  let volume=0n;
  for(const [c,limits] of grid(n,bias,idx,other)) {
    const cell=vertices(n,c,limits,bias);
    const mass=limits.reduce((p,[a,b])=>p*(b-a+1n),1n);
    volume+=mass;
    stats.cells++;
    const [src,s,e,j]=ps.map((p,i)=>run(p,cell,i?'all':view));
    if(!src.valid)continue;
    need(!e.valid||equal(e.out,src.out));
    need(j.valid===(s.valid&&e.valid)&&(!j.valid||equal(j.out,s.out)));
    const hit=Number(!s.valid||!equal(src.out,s.out))+2*Number(!e.valid);
    counts[hit]+=mass;
    if(!s.valid)counts[4]+=mass;
    const cols=[cell.fill(1n),...cell.args,...src.obs].map(v=>newton(v,cell.spans,true));
    for(let j=0;j<cols[0].length;j++)bag[hit].push(cols.map(v=>v[j]));
    stats.probes+=cols[0].length;
    if(bag[hit].length>192)bag[hit]=compress(bag[hit],w).chosen.map(i=>bag[hit][i]);
  }
  need(volume===two(4*n));
}
