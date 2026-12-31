#!/usr/bin/env node
// Use MSB-first order. Remove the free factor only after checking
// absence of all abstract variables below each outcome node.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,shape} from './verify_barrel.mjs';
import {interpret} from './verify_outcomes.mjs';
import {reach} from './verify_profile.mjs';
const check = x => {if (!x) throw Error("product cut");};

function project(ep,ns) {
  interpret(new Binary(),ep,ns.map(n=>Array(n).fill(0)));
  const p=structuredClone(ep.program);
  const values=new Map(ns.map((_,i)=>['%a'+i,'%a'+i]));
  const j=p.ops.findIndex(r=>r[0]==='mul');
  for(let i=0;i<j;i++) {
    const [op,,[a],opts]=p.ops[i];
    if(op==='zext'&&!opts.length&&values.has(a)) values.set('%t'+i,values.get(a));
  }
  const [,w,terms,flags]=p.ops[j], name='%t'+j;
  check(!flags.length);
  let width=w;
  const next=p.ops[j+1];
  if(next[0]==='trunc'&&next[2][0]===name){
    check(!p.ops.slice(j+2).some(t=>t[2].includes(name))&&
          !ep.returns.includes(name)&&p.ret[1]!==name);
    width=next[4];
  }
  check(width>=2&&width<=w);
  const factors=terms.map(t=>values.has(t)?values.get(t):String(BigInt.asUintN(width,BigInt(t)))).sort();
  const key=JSON.stringify([width,factors]);
  p.widths.push(width);
  const v='%a'+ns.length;
  p.ops[j]=width===w?['or',w,['0',v],[],0]:['zext',width,[v],[],w];
  return {key,width,data:{...ep,program:p}};
}

export function audit(msg) {
  check(shape(msg,'left,right'));
  const ns=msg.left.program.widths;
  check(Array.isArray(ns)&&ns.length>0&&ns.length<12&&
        ns.every(n=>Number.isInteger(n)&&n>=1&&n<=64));
  const a=project(msg.left,ns),b=project(msg.right,ns);
  check(a.key===b.key);
  const m=new Binary(),width=a.width;
  let n=0;
  const word=w=>Array.from({length:w},()=>m.branch(n++,0,1));
  const xs=ns.map(word);
  xs.push(word(width));
  const u=interpret(m,a.data,xs),v=interpret(m,b.data,xs);
  check(u.out.length===v.out.length);
  const safe=new Set([0,1]);
  function independent(z){
    if(safe.has(z))return;
    check(m.vars[z]<n-width);
    independent(m.low[z]);
    independent(m.high[z]);
    safe.add(z);
  }
  function count(z){
    independent(z);
    return reach(m,z,n,0)>>BigInt(width);
  }
  const totals=u.masks.flatMap(x=>v.masks.map(y=>count(m.and(x,y))));
  const neq=m.neg(m.eq(u.out,v.out));
  const diff=count(m.and(m.and(u.masks[2],v.masks[2]),neq));
  totals[8]-=diff;
  totals.push(diff);
  check(totals[8]>=0n&&totals.reduce((x,y)=>x+y)===1n<<BigInt(n-width));
  return {counts:totals.map(String),width,nodes:m.vars.length};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch{console.log("REJECTED");}
  }
