#!/usr/bin/env node
// Propagate masses down the graph. Subtract the concrete mismatch from
// the last of nine cells instead of counting its complement separately.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,shape} from './verify_barrel.mjs';
import {reach} from './verify_profile.mjs';
const check=x=>{if(!x)throw Error("outcome statement");};
const index=(x,n)=>Number.isInteger(x)&&x>=0&&x<n;

export function interpret(m,ep,xs) {
  check(shape(ep,'noundef,program,returns')&&typeof ep.noundef==='boolean');
  const p=ep.program,tests=ep.returns;
  check(Array.isArray(tests)&&tests.length&&tests.length<=32);
  check(shape(p,'ops,ret,widths')&&Array.isArray(p.widths)&&p.widths.length===xs.length&&
        xs.every((x,i)=>x.length===p.widths[i]));
  const data=[];
  const [out,concrete,guards]=compute(m,p,xs,data);
  const last=p.ops.at(-1);
  check(guards===1&&p.ops.every(r=>r[3].length===0)&&
        last[0]==='lshr'&&last[1]===1&&last[2][0]==='0');
  const vars=new Map([['0',[0]],['1',[1]]]);
  xs.forEach((v,i)=>vars.set('%a'+i,v));
  data.slice(0,-1).forEach((v,i)=>vars.set('%t'+i,v));
  function get(t){
    const bits=vars.get(t);
    check(bits&&bits.length===1);
    return bits[0];
  }
  const hit=tests.map(get).reduce((r,x)=>m.apply(2,r,x),0);
  check(m.and(hit,concrete)===concrete&&get(last[2][1])===m.neg(concrete));
  const poison=ep.noundef?0:m.and(hit,m.neg(concrete));
  return {out,masks:[m.neg(m.apply(2,poison,concrete)),poison,concrete]};
}

export function audit(msg) {
  check(shape(msg,'left,order,right,split'));
  const {order,split,left,right}=msg,ns=left.program.widths;
  check(Array.isArray(ns)&&ns.length>=1&&ns.length<=12&&ns.every(w=>index(w,65)&&w));
  const n=ns.reduce((a,b)=>a+b);
  check(Array.isArray(order)&&order.length===n&&index(split,Math.min(6,n)+1));
  const counts=Array(10).fill(0n);
  let nodes=0;
  for(let i=0;i<(1<<split);i++) {
    const m=new Binary(),xs=ns.map(w=>Array(w).fill(-1));
    order.forEach((t,j)=>{
      check(Array.isArray(t)&&t.length===2&&index(t[0],ns.length)&&index(t[1],ns[t[0]]));
      const [a,b]=t,k=ns[a]-1-b;
      check(xs[a][k]===-1);
      xs[a][k]=j<split?((i>>j)&1):m.branch(j,0,1);
    });
    const a=interpret(m,left,xs),b=interpret(m,right,xs);
    check(a.out.length===b.out.length);
    a.masks.forEach((x,r)=>b.masks.forEach((y,c)=>{
      counts[3*r+c]+=reach(m,m.and(x,y),n,split);
    }));
    const neq=m.neg(m.eq(a.out,b.out));
    counts[9]+=reach(m,m.and(m.and(a.masks[2],b.masks[2]),neq),n,split);
    nodes=Math.max(nodes,m.vars.length);
  }
  counts[8]-=counts[9];
  check(counts[8]>=0n&&counts.reduce((a,b)=>a+b)===1n<<BigInt(n));
  return {counts:counts.map(String),nodes};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch{console.log("REJECTED");}
  }
