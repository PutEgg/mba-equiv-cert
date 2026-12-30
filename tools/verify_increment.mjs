#!/usr/bin/env node
// An independent check of the original minimum and one extra reading.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {shape} from './verify_barrel.mjs';
import {compress, sample, readWord, verify as verifySource} from './verify_diagram_set.mjs';

function demand(condition) {
  if (!condition) throw new Error('invalid incremental certificate');
}
const ones=n=>(1n<<BigInt(n))-1n;

// Work backwards only along count and data dependencies. A one bit in
// zeros() certifies that the corresponding program bit must be zero.
function limit(p,site,w) {
  const [,n,[x,count]]=p.ops[site];
  const memo=new Map();
  function zeros(key,width) {
    if (!key.startsWith('%')) return ones(width)^BigInt(key);
    if (key.startsWith('%a')) return 0n;
    if (memo.has(key)) return memo.get(key);
    const [op,k,args]=p.ops[Number(key.slice(2))];
    const arg=i=>zeros(args[i],k);
    let result=0n;
    switch(op) {
      case 'and': result=arg(0)|arg(1); break;
      case 'xor':
      case 'or': result=arg(0)&arg(1); break;
      case 'select': result=arg(1)&arg(2); break;
      case 'trunc': result=arg(0)&ones(width); break;
      case 'zext': result=arg(0)|(ones(width)^ones(k)); break;
      case 'shl':
      case 'lshr': {
        if (!args[1].startsWith('%')) {
          const mask=ones(k)^arg(0), d=BigInt(args[1]);
          const maybe=op==='shl'?mask<<d:mask>>d;
          result=ones(k)^BigInt.asUintN(k,maybe);
        }
        break;
      }
    }
    memo.set(key,result);
    return result;
  }
  if (x===ones(n).toString() || x===(1n<<BigInt(n-1)).toString()) return 0;
  if (zeros(x,n)>>BigInt(n-1)) return 0;
  const absent=zeros(count,n);
  for (let q=n-1;q>0;--q) if ((absent&BigInt(q))===0n) return w-(n-q);
  return 0;
}

export function verify(p,site,c) {
  try {
    demand(shape(c,'base,extra,separators') && verifySource(p,c.base));
    demand(Number.isInteger(site) && site>=0 && site<p.ops.length && p.ops.length<80);
    const [op,n,args]=p.ops[site];
    demand(op==='lshr');
    const w=Math.max(...p.widths,...p.ops.flatMap(t=>[t[1],t[4]]));
    demand(Array.isArray(c.extra) && c.extra.length<2);
    const program={...p,ops:[...p.ops,['ashr',n,args,[],0]]};
    const rows=[...c.base.points,...c.extra].map(pt=>sample(program,pt));
    const old=c.base.points.map(pt=>sample(p,pt));
    demand(compress(rows,w).size===compress(old,w).size+limit(p,site,w));
    demand(Array.isArray(c.separators) && c.separators.length===rows[0].length);
    const coeff=c.separators.map(v=>{
      demand(Array.isArray(v) && v.length===rows.length);
      return v.map(s=>readWord(s,w));
    });
    for (let j=0;j<rows.length;j++) {
      rows.forEach((r,i)=>{
        const dot=r.reduce((s,v,l)=>s+v*coeff[l][j],0n);
        demand(BigInt.asUintN(w,dot)===(i===j?1n<<BigInt(w-1):0n));
      });
    }
    return true;
  } catch {
    return false;
  }
}
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const t=JSON.parse(line);
      const ok=shape(t,'certificate,program,site') && verify(t.program,t.site,t.certificate);
      console.log(ok?'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}
