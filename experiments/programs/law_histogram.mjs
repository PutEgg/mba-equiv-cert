// Regenerate the quotient histogram with an MSB-first word interpreter.
// Validate the supplied change of coordinates on the reference points,
// form the character roots separately and propagate counts by prefix.
import {createInterface} from 'node:readline';
import {Binary, compute, parseNumber} from '../../tools/verify_barrel.mjs';

function need(test) {
  if (!test) throw new Error('invalid quotient histogram');
}

function graph(m,p,q,xs) {
  const terms=[];
  const [v,d,g]=compute(m,p,xs,terms), [u,e,f]=compute(m,q,xs);
  const live=m.and(d,g);
  const bad=m.and(live,m.neg(m.all([e,f,m.eq(v,u)])));
  return {live,bad,row:[[1],...xs,...terms]};
}

function root(m,live,row,col,w) {
  const cache=new Map(), half=1n<<BigInt(w-1);
  function acc(terms,i,z) {
    if (!i || !z) return;
    const v=BigInt.asUintN(w,(terms.get(i)??0n)+z);
    if (v===0n) terms.delete(i);
    else terms.set(i,v);
  }
  function visit(g,terms) {
    if (!g || !terms.size) return 0;
    if (terms.size===1 && terms.has(1)) {
      need(terms.get(1)===half);
      return g;
    }
    const key=g+'|'+[...terms].sort((a,b)=>b[0]-a[0]).map(([j,z])=>j+'='+z).join(',');
    if (cache.has(key)) return cache.get(key);
    let i=m.vars[g];
    for (const j of terms.keys()) i=Math.min(i,m.vars[j]);
    need(Number.isFinite(i));
    function take(branch) {
      const next=new Map();
      for (const [j,x] of terms)
        acc(next,m.vars[j]===i ? branch[j] : j,x);
      return visit(m.vars[g]===i ? branch[g] : g,next);
    }
    const high=take(m.high), low=take(m.low);
    const answer=m.branch(i,low,high);
    if (cache.size>400000) cache.clear();
    cache.set(key,answer);
    return answer;
  }
  const terms=new Map();
  for (let i=0;i<row.length;i++) {
    const xs=row[i];
    for (let b=0;b<xs.length;b++)
      acc(terms,xs[b],col[i]<<BigInt(xs.length-1-b));
  }
  return visit(live,terms);
}

function forward(m,roots,n) {
  // Accumulate weights in increasing levels. Both a skipped prefix and
  // a skipped suffix contribute to the number of distinct assignments.
  const levels=Array.from({length:n+1},()=>new Map());
  function push(nodes,mass,start) {
    if (!nodes[0]) return;
    const pos=Math.min(n,...nodes.map(i=>m.vars[i]));
    need(pos>=start);
    const key=nodes.join(',');
    const part=levels[pos];
    part.set(key,(part.get(key)??0n)+(mass<<BigInt(pos-start)));
  }
  push(roots,1n,0);
  for (let i=0;i<n;i++) {
    for (const [key,volume] of levels[i]) {
      const now=key.split(',').map(Number);
      for (const branch of [m.high,m.low])
        push(now.map(v=>m.vars[v]===i?branch[v]:v),volume,i+1);
    }
    levels[i].clear();
  }
  const out=[];
  for (const [key,value] of levels[n]) {
    const [live,group,bad,...bits]=key.split(',').map(Number);
    need(live===1 && bits.every(x=>x===0 || x===1));
    const tag=bits.reduceRight((v,b)=>v*2+b,0);
    out.push([group,tag,bad,value.toString()]);
  }
  return out;
}

function histogram({left,right,points,order,columns,subset}) {
  const m=new Binary(), ns=left.widths;
  const w=Math.max(...ns,...left.ops.flatMap(a=>[a[1],a[4]]));
  const dim=1+ns.length+left.ops.length, k=points.length;
  need(k>0 && k<=24 && columns.length===k);
  const columnsInt=columns.map(col=>col.map(BigInt));
  for (let i=0;i<k;i++) {
    const xs=ns.map((n,j)=>parseNumber(points[i][j],n));
    const {live,row}=graph(new Binary(),left,right,xs);
    need(live===1 && row.length===dim);
    const values=row.map(t=>t.reduce((z,b)=>2n*z+BigInt(b),0n));
    for (let j=0;j<k;j++) {
      const col=columnsInt[j];
      need(col.length===dim);
      const z=values.reduce((a,v,index)=>a+col[index]*v,0n);
      need(BigInt.asUintN(w,z)===(i===j?1n<<BigInt(w-1):0n));
    }
  }
  const xs=ns.map(n=>Array(n).fill(null));
  need(order.length===ns.reduce((x,y)=>x+y));
  order.forEach(([i,b],j)=>{
    need(xs[i][ns[i]-1-b]===null);
    xs[i][ns[i]-1-b]=m.branch(j,0,1);
  });
  const {live,bad,row}=graph(m,left,right,xs);
  let group=0;
  if (subset) {
    const [i,low]=subset;
    need(0<=low && low<ns[i]);
    group=m.all(xs[i].slice(0,ns[i]-low).map(x=>m.neg(x)));
  }
  const labels=columnsInt.map(c=>root(m,live,row,c,w));
  return {data:forward(m,[live,group,bad,...labels],order.length),nodes:m.vars.length};
}

for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity}))
  console.log(JSON.stringify(histogram(JSON.parse(line))));
