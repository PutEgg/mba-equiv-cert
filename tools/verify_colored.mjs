#!/usr/bin/env node
// Compute the enlarged return space and each error stratum separately.
// A point in a fiber is obtained by forcing infeasible edges of its guard.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';
import {measure} from './verify_exposure.mjs';
import {partsOf,project,retract,rowsOf} from './verify_cofactors.mjs';

function need(b){if(!b)throw Error("invalid endpoint certificate");}
const index=(x,n)=>Number.isInteger(x)&&x>=0&&x<n;
const word=a=>a.reduce((v,i)=>2n*v+BigInt(i),0n);

function pair(m,a,b,xs,view) {
  const {live,ret,data}=project(m,a,xs,view);
  const [r,v,h]=compute(m,b,xs);
  need(r.length===ret.length);
  const valid=m.and(v,h);
  const hit=m.neg(m.and(valid,m.eq(ret,r)));
  const y=r.map(i=>m.and(valid,i));
  return {live,hit,data,y};
}

export function audit(msg) {
  need(shape(msg,"left,proof,right,view"));
  const {left:a,right:b,view,proof:c}=msg;
  need(shape(c,"fiber,high,low,order,split"));
  for(const p of [a,b]) {
    need(shape(p,"ops,ret,widths")&&Array.isArray(p.ops)&&p.ops.length<=(p===a?512:256));
    need(Array.isArray(p.widths)&&p.widths.length&&p.widths.length<=12);
    need(p.widths.every(n=>index(n,65)&&n));
  }
  need(a.widths.length===b.widths.length&&a.widths.every((v,i)=>b.widths[i]===v));
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(t=>[t[1],t[4]]));
  const n=a.widths.reduce((x,y)=>x+y);
  need(w&&index(w,65)&&Array.isArray(c.order)&&c.order.length===n&&index(c.split,Math.min(n,6)+1));
  need(Array.isArray(c.low)&&Array.isArray(c.high)&&c.low.length===c.high.length&&
        c.low.length>0&&c.low.length<=1024);
  const trials=[];
  for(const label of ["low","high"]) {
    const pts=c[label];
    need(new Set(pts.map(u=>u.join(','))).size===pts.length);
    let hits=0;
    const rows=pts.map(t=>{
      need(Array.isArray(t)&&t.length===a.widths.length);
      const xs=t.map((u,i)=>parseNumber(u,a.widths[i]));
      const {live,hit,data}=pair(new Binary(),a,b,xs,view);
      need(live===1);
      hits+=hit;
      return [1n,...xs.map(word),...data.map(word)];
    });
    trials.push({label,hits,volume:compress(rows,w).size});
  }
  const groups=[[],[]],stats={nodes:0,probes:0,cells:0};
  for(let fixed=0;fixed<2**c.split;fixed++) {
    const m=new Binary(),xs=a.widths.map(k=>Array(k).fill(null));
    c.order.forEach((t,j)=>{
      need(Array.isArray(t)&&t.length===2);
      const [i,p]=t;
      need(index(i,xs.length)&&index(p,xs[i].length));
      const pos=xs[i].length-1-p;
      need(xs[i][pos]===null);
      xs[i][pos]=j<c.split?(fixed>>j)&1:m.branch(j,0,1);
    });
    const {live,hit,data,y}=pair(m,a,b,xs,view);
    need(Number.isInteger(c.fiber)&&c.fiber>=-1&&c.fiber<data.length);
    const sel=c.fiber===-1?[]:data[c.fiber];
    for(const k of [0,1]) {
      const active=m.and(live,k?hit:m.neg(hit));
      if(!active) continue;
      for(const g of partsOf(m,active,sel)) {
        const signals=retract(m,g,[[1],...xs,...data,y]);
        const t=rowsOf(m,signals,n);
        stats.probes+=t.stats.probes;
        stats.cells++;
        const keep=compress(t.rows,w).chosen;
        for(const j of keep) groups[k].push(t.rows[j]);
      }
    }
    stats.nodes=Math.max(stats.nodes,m.vars.length);
  }
  const result=measure(w,groups);
  for(const t of trials) {
    need(c.low.length===result.k&&t.volume===result.volume&&t.hits===result[t.label]);
  }
  return {result,stats};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch{console.log("REJECTED");}
  }
}
