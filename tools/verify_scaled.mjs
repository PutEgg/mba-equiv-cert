#!/usr/bin/env node
// Give each wire a scale of one or the chosen unit. No rescaled
// quantity is allowed to decide a branch or a count.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,parseNumber,shape} from './verify_barrel.mjs';
import {evaluate,audit as inspect} from './verify_cofactors.mjs';

function need(b){if(!b)throw Error("bad scale");}
const number=(s,n)=>parseNumber(s,n).reduce((a,b)=>2n*a+BigInt(b),0n);

function adjust(p,j,w,scale) {
  let inv=1n;
  for(let b=1;b<w;b*=2)inv=BigInt.asUintN(w,inv*(2n-inv*scale));
  need(BigInt.asUintN(w,inv*scale)===1n);
  const change=new Set(['%a'+j]);
  const ops=p.ops.map(([op,n,x,f,d],k)=>{
    const flags=x.map(t=>change.has(t));
    if(!flags.some(i=>i))return [op,n,x,f,d];
    need(n===w&&!f.length&&!d&&x.length===2&&flags[0]!==flags[1]);
    if(op==='shl') {
      need(flags[0]);
      change.add('%t'+k);
      return [op,n,x,f,d];
    }
    need(op==='mul');
    const terms=x.map((t,i)=>flags[i]?t:String(BigInt.asUintN(w,number(t,w)*inv)));
    return [op,n,terms,f,d];
  });
  need(!change.has(p.ret[1]));
  return {...p,ops};
}

export function audit(msg) {
  need(shape(msg,'factor,input,left,proof,right,views'));
  const {left:a,right:b,input:j,views,proof:p}=msg;
  for(const z of [a,b]){
    need(shape(z,'ops,ret,widths')&&Array.isArray(z.ops)&&z.ops.length<=512);
    need(Array.isArray(z.widths)&&z.widths.length&&z.widths.length<=12);
    need(z.widths.every(n=>Number.isInteger(n)&&n>0&&n<=64));
  }
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(t=>[t[1],t[4]]));
  need(w>=2&&w<=64&&Number.isInteger(j)&&j>=0&&j<a.widths.length);
  need(a.widths.length===b.widths.length&&a.widths.every((v,k)=>v===b.widths[k])&&a.widths[j]===w);
  const factor=number(msg.factor,w);
  need(factor&1n);
  const [left,right]=[a,b].map(t=>adjust(t,j,w,factor));
  need(Array.isArray(p.points)&&p.points.length&&p.points.length<=1024);
  const points=p.points.map(row=>{
    need(Array.isArray(row)&&row.length===a.widths.length);
    const xs=row.map((v,i)=>parseNumber(v,a.widths[i]));
    need(evaluate(new Binary(),a,b,xs,views).live===1);
    return row.map((t,i)=>i===j?String(BigInt.asUintN(w,BigInt(t)*factor)):t);
  });
  return inspect({left,right,views,proof:{...p,points}});
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href)
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch{console.log("REJECTED");}
  }
