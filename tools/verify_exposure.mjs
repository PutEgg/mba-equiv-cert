#!/usr/bin/env node
// Check exact exposure by spanning the two input regions independently.
// The target may be undefined on valid source inputs.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,shape,parseNumber} from './verify_barrel.mjs';
import {compress,local} from './verify_diagram_set.mjs';

function need(b) { if (!b) throw Error('invalid exposure claim'); }
const index=(x,n)=>Number.isInteger(x) && x>=0 && x<n;
const toInt=t=>t.reduce((s,b)=>2n*s+BigInt(b),0n);

function interpret(a,b,cols,m,xs) {
  const values=[];
  const [x,v,g]=compute(m,a,xs,values);
  const [y,w,h]=compute(m,b,xs);
  need(x.length===y.length);
  const live=m.and(v,g), ok=m.and(h,w);
  const equal=m.and(ok,m.eq(x,y));
  const trace=xs.concat(cols.map(i=>values[i]));
  return {live,hit:m.neg(equal),trace,answer:y.map(z=>m.and(z,ok))};
}

export function regions(a,b,c,p) {
  for (const prog of [a,b]) {
    need(shape(prog,'ops,ret,widths') && Array.isArray(prog.ops) && prog.ops.length<=80);
    need(Array.isArray(prog.widths) && prog.widths.length && prog.widths.length<=12);
    need(prog.widths.every(i=>index(i,65)&&i));
  }
  need(String(a.widths)===String(b.widths));
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(t=>[t[1],t[4]]));
  need(index(w,65)&&w);
  need(Array.isArray(c)&&c.every((v,j)=>index(v,a.ops.length)&&(!j||v>c[j-1])));
  const bits=a.widths.reduce((x,y)=>x+y);
  need(Array.isArray(p.order) && p.order.length===bits && index(p.split,Math.min(bits,6)+1));
  const groups=[[],[]];
  for (let fixed=0;fixed<2**p.split;fixed++) {
    const m=new Binary(), xs=a.widths.map(n=>Array(n).fill(null));
    p.order.forEach((u,j)=>{
      need(Array.isArray(u)&&u.length===2);
      const [i,k]=u;
      need(index(i,xs.length)&&index(k,xs[i].length));
      const pos=xs[i].length-k-1;
      need(xs[i][pos]===null);
      xs[i][pos]=j<p.split?(fixed>>j)&1:m.branch(j,0,1);
    });
    const {live,hit,trace,answer}=interpret(a,b,c,m,xs);
    for(let t=0;t<2;t++) {
      const active=m.and(live,t?hit:m.neg(hit));
      if(active) groups[t].push(...local(m,active,[...trace,answer],w));
    }
  }
  return {w,groups};
}

export function sample(a,b,c,u) {
  need(Array.isArray(u)&&u.length===a.widths.length);
  const xs=u.map((s,i)=>parseNumber(s,a.widths[i]));
  const {live,hit,trace,answer}=interpret(a,b,c,new Binary(),xs);
  need(live===1);
  return {hit,row:[1n,...trace.map(toInt),toInt(answer)]};
}

export function measure(w,groups) {
  const plain=row=>row.slice(0,-1);
  const both=groups.flat();
  need(both.length);
  const source=both.map(plain);
  const size=rows=>compress(rows,w).size;
  const twice=rows=>rows.map(r=>r.map(x=>2n*x));
  const rank=rows=>size(rows)-size(twice(rows));
  const volume=size(source);
  const k=rank(source);
  const word=rank(both);
  const flag=rank(groups.flatMap((g,i)=>g.map(r=>plain(r).concat([BigInt(i)]))));
  const reduced=twice(source), base=size(reduced);
  const relative=t=>size(reduced.concat(groups[t].map(plain)))-base;
  const low=k-relative(0), high=relative(1);
  need(0<=low && low<=high && high<=k);
  need([word,flag].every(v=>v===k || v===k+1));
  return {w,k,volume,word,flag,low,high};
}

export function confirm(a,b,c,p,report) {
  const {w,k,volume,low,high}=report;
  const kept=[];
  for(const [points,n] of [[p.low,low],[p.high,high]]) {
    need(Array.isArray(points)&&points.length===k);
    let hits=0;
    const rows=points.map(u=>{
      const z=sample(a,b,c,u);
      kept.push(z);
      hits+=z.hit;
      return z.row.slice(0,-1);
    });
    need(hits===n && compress(rows,w).size===volume && new Set(points.map(u=>u.join('/'))).size===k);
  }
  return kept;
}

export function audit(msg) {
  need(shape(msg,'columns,left,proof,right'));
  const {left:a,right:b,columns:c,proof:p}=msg;
  need(shape(p,'high,low,order,split'));
  need(Array.isArray(p.low)&&Array.isArray(p.high)&&p.low.length===p.high.length);
  const {w,groups}=regions(a,b,c,p);
  const report=measure(w,groups);
  confirm(a,b,c,p,report);
  return report;
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch {console.log('REJECTED');}
  }
}
