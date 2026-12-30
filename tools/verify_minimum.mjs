#!/usr/bin/env node
// Independent matrix checks and word evaluation. Usage in docs/MINIMUM_FORMAT.md.
import {readFileSync} from "node:fs";
import {createInterface} from "node:readline";
import {pathToFileURL} from "node:url";
import {bridge} from "./verify_bridge.mjs";
import {readPair} from "./verify_shift.mjs";
import {verify as equal} from "./verify_precision.mjs";

function need(b) {
  if (!b) throw Error("bad minimum-set evidence");
}

function unit(rows) {
  const pivots=new Map();
  for (const row of rows) {
    let v=row.reduce((b,x)=>(b<<1n)|(x&1n),0n);
    while (v && pivots.has(v & -v)) v ^= pivots.get(v & -v);
    need(v!==0n);
    pivots.set(v & -v,v);
  }
}

export function verify(words,w,c) {
  try {
    need(Array.isArray(words) && words.length>=1 && words.length<=64);
    need(c.format==="affine-minimum-1" && w===c.width && JSON.stringify(words)===JSON.stringify(c.words));
    const mixed=Object.hasOwn(c,"mix");
    need(Object.keys(c).sort().join(",")==="exponents,format,"+(mixed?"mix,":"")+
         "p,points,proofs,q,separators,width,words");
    const parsed=words.map(x=>readPair(x,"0",w,false));
    const names=[...new Set(parsed.flatMap(q=>[...q.names]))].sort(), mask=parsed[0].mask;
    const d=words.length+1,n=c.points.length;
    need(names.length<=32 && n>0 && n<=d);

    function decode(a,h,k) {
      need(Array.isArray(a) && a.length===h);
      return a.map(row=>{
        need(Array.isArray(row) && row.length===k);
        return row.map(x=>{
          need(typeof x==="string" && /^(0|[1-9][0-9]{0,19})$/.test(x) && BigInt(x)<=mask);
          return BigInt(x);
        });
      });
    }

    function multiply(x,y) {
      return x.map(row=>y[0].map((_,j)=>row.reduce((s,v,i)=>s+v*y[i][j],0n)&mask));
    }

    function diagonal(x,entries) {
      x.forEach((r,i)=>r.forEach((v,j)=>need(v===(i===j?entries[i]:0n))));
    }

    const b=decode(c.points,n,names.length).map(pt=>{
      const env=new Map(names.map((name,i)=>[name,pt[i]]));
      function val({op,a,b}) {
        if (op==="var") return env.get(a);
        if (op==="const") return a&mask;
        const x=val(a);
        if (op==="~") return mask^x;
        if (op==="neg") return -x&mask;
        if (op==="**") return (x**b.a)&mask;
        const y=val(b);
        if (op===">>" || op==="<<") return y>=BigInt(w)?0n:(op===">>"?x>>y:(x<<y)&mask);
        return {"+":x+y,"-":x-y,"*":x*y,"|":x|y,"^":x^y,"&":x&y}[op]&mask;
      }
      return [1n,...parsed.map(t=>val(t.roots[0]))];
    });
    diagonal(multiply(b,decode(c.separators,d,n)),Array(n).fill(1n<<BigInt(w-1)));
    const p=decode(c.p,n,n),q=decode(c.q,d,d),e=c.exponents;
    unit(p);
    unit(q);
    need(Array.isArray(e) && e.length===n && e.every(t=>Number.isInteger(t) && t>=0 && t<w));
    diagonal(multiply(p,multiply(b,q)),e.map(t=>1n<<BigInt(t)));
    let columns=[];
    for (let j=0;j<d;j++) {
      const r=j<n?e[j]:w;
      if (r) columns.push(q.map(row=>(row[j]<<BigInt(w-r))&mask));
    }
    if (mixed) {
      need(columns.length>0);
      const mix=decode(c.mix,columns.length,columns.length);
      unit(mix);
      columns=multiply(mix,columns);
    }
    need(Array.isArray(c.proofs) && c.proofs.length===columns.length);
    for (let k=0;k<columns.length;k++) {
      let proof=c.proofs[k];
      const col=columns[k];
      need(col.some(x=>x!==0n));
      if (proof.format==="gate-elimination-1") {
        need(typeof proof.parity==="boolean" && Object.keys(proof).sort().join(",")==="format,parity");
        need(bridge(parsed.map(t=>t.roots[0]),col,w,proof.parity));
        continue;
      }
      const reduced=proof.format==="divisible-column-1";
      let factor=1n;
      if (reduced) {
        const nonzero=col.reduce((a,b)=>a|b,0n);
        factor=nonzero&-nonzero;
        need(factor>1n && Object.keys(proof).sort().join(",")==="format,proof");
        proof=proof.proof;
      }
      const terms=[];
      col.forEach((x,i)=>{
        if (x) terms.push((x/factor).toString()+"*("+(i?words[i-1]:"1")+")");
      });
      let lhs=terms.join("+");
      if (reduced) lhs="("+lhs+")&"+(mask/factor).toString();
      need(equal(lhs,"0",w,proof));
    }
    return true;
  } catch { return false; }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  if (process.argv.length===3 && process.argv[2]==="--jsonl") {
    for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
      let ok=false;
      try {
        const r=JSON.parse(line);
        ok=verify(r.words,r.width,r.certificate);
      } catch {}
      console.log(ok?"VERIFIED":"REJECTED");
    }
  } else {
    let ok=false;
    try {
      const [a,width,b,file,...words]=process.argv.slice(2);
      need(a==="--width" && b==="--cert");
      ok=verify(words,Number(width),JSON.parse(readFileSync(file,"utf8")));
    } catch {}
    console.log(ok?"VERIFIED":"REJECTED");
    process.exitCode=ok?0:1;
  }
}
