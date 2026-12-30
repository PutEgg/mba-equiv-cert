#!/usr/bin/env node
// A common prefix can be overapproximated with unconstrained shared words.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape,verify as barrel} from './verify_barrel.mjs';

function demand(b) {
  if (!b) throw new Error('bad prefix proof');
}

export function verify(a,b,c) {
  try {
    demand(shape(c,'order,point,prefix,split'));
    const k=c.prefix;
    demand(Number.isInteger(k) && k>0 && Array.isArray(c.point));
    for (const p of [a,b]) {
      demand(shape(p,'ops,ret,widths') && Array.isArray(p.widths));
      demand(p.widths.length===c.point.length && p.widths.length>0 && p.widths.length<=12);
      demand(p.widths.every(n=>Number.isInteger(n) && n>=1 && n<=64));
      const inputs=p.widths.map((w,i)=>parseNumber(c.point[i],w));
      const [,domain,flags]=compute(new Binary(),p,inputs);
      demand(domain===1 && flags===1 && k<=p.ops.length);
    }
    demand(JSON.stringify(a.widths)===JSON.stringify(b.widths) && a.ret[0]===b.ret[0]);
    const terms=p=>[p.ret[1],...p.ops.slice(k).flatMap(x=>x[2])];
    const refs=new Set([...terms(a),...terms(b)]);
    const widths=a.widths.slice(), names=new Map();
    for (let i=0; i<k; i++) {
      const op=a.ops[i];
      demand(JSON.stringify(op)===JSON.stringify(b.ops[i]) && op[3].length===0);
      if (refs.has('%t'+i)) {
        names.set('%t'+i,'%a'+widths.length);
        widths.push(op[4]||op[1]);
      }
    }
    function suffix(p) {
      const env=new Map(names);
      const read=v=>v.startsWith('%t')?env.get(v):v;
      const ops=p.ops.slice(k).map(([code,n,args,fs,d],j)=>{
        const result=[code,n,args.map(read),fs,d];
        env.set('%t'+(j+k),'%t'+j);
        return result;
      });
      return {widths,ops,ret:[p.ret[0],read(p.ret[1])]};
    }
    return barrel(suffix(a),suffix(b),{order:c.order,split:c.split});
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const r=JSON.parse(line);
      const ok=shape(r,'left,proof,right') && verify(r.left,r.right,r.proof);
      console.log(ok?'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}
