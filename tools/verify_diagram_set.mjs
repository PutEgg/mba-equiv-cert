#!/usr/bin/env node
// Minimum complete test sets on all defined evaluations of a typed DAG.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape} from './verify_barrel.mjs';
import {infer} from './verify_domain.mjs';

function need(b) {
  if (!b) throw new Error('invalid diagram certificate');
}
const int = (x,n) => Number.isInteger(x) && x>=0 && x<n;
const pow = n => 1n << BigInt(n);
function readWord(t,n) {
  return parseNumber(t,n).reduce((z,b)=>2n*z+BigInt(b),0n);
}

// The pivot divides every live entry. Eliminate using odd inverses via lifting.
function compress(rows,w) {
  const mask=pow(w)-1n;
  let live=rows.map((row,i)=>[i,row.map(x=>x&mask)]);
  let size=0;
  const chosen=[];
  while (live.length) {
    let min=pow(w), best=-1, col;
    outer: for (let r=live.length-1;r>=0;r--) {
      const v=live[r][1];
      for (let j=v.length-1;j>=0;j--) {
        if (v[j]===0n) continue;
        const div=v[j]&-v[j];
        if (div<min) {
          min=div; best=r; col=j;
          if (div===1n) break outer;
        }
      }
    }
    if (best<0) break;
    const [index,pivot]=live.splice(best,1)[0];
    chosen.push(index);
    size+=w-min.toString(2).length+1;
    const unit=pivot[col]/min;
    let inv=1n;
    for (let n=1;n<w;n*=2) inv=(inv*(2n-unit*inv))&mask;
    need((inv*unit&mask)===1n);
    const active=[];
    pivot.forEach((x,j)=>{ if (x!==0n) active.push(j); });
    const remaining=[];
    for (const pair of live) {
      const r=pair[1];
      if (r[col]!==0n) {
        const factor=(r[col]/min*inv)&mask;
        for (const j of active) r[j]=(r[j]-factor*pivot[j])&mask;
        need(r[col]===0n);
      }
      if (r.some(v=>v!==0n)) remaining.push(pair);
    }
    live=remaining;
  }
  return {chosen,size};
}

function values(m,p,xs) {
  const words=xs.slice();
  const [,domain,guards]=compute(m,p,xs,words);
  return [m.and(domain,guards),words];
}

function sample(p,point) {
  need(Array.isArray(point) && point.length===p.widths.length);
  const xs=point.map((t,i)=>parseNumber(t,p.widths[i]));
  const [live,v]=values(new Binary(),p,xs);
  need(live===1);
  return [1n,...v.map(word=>word.reduce((s,b)=>s*2n+BigInt(b),0n))];
}

// Evaluate on actual suffixes. A node is computed only when visited, and
// equal later subgraphs are shared across all the outgoing differences.
function evaluateMany(m,lists) {
  const memo=new Map([[0,0n],[1,pow(lists.length)-1n]]);
  const coordinate=new Map();
  return function get(node) {
    if (memo.has(node)) return memo.get(node);
    const k=m.vars[node];
    if (!coordinate.has(k)) {
      const bit=pow(k);
      let r=0n;
      lists.forEach((p,j)=>{if (p&bit) r|=pow(j);});
      coordinate.set(k,r);
    }
    const use=coordinate.get(k);
    const x=(get(m.high[node])&use)|(get(m.low[node])&~use);
    memo.set(node,x);
    return x;
  };
}

function local(m,live,words,w) {
  const roots=words.map(word=>word.map(x=>m.and(live,x)));
  const layers=new Map(), seen=new Set();
  const todo=[live,...roots.flat()];
  while (todo.length) {
    const x=todo.pop();
    if (x<2 || seen.has(x)) continue;
    const i=m.vars[x];
    seen.add(x);
    need(seen.size<=30000);
    if (!layers.has(i)) layers.set(i,[]);
    layers.get(i).push(x);
    todo.push(m.high[x],m.low[x]);
  }
  const tests=[0n];
  for (const i of [...layers.keys()].sort((a,b)=>b-a)) {
    const level=layers.get(i);
    need(tests.length*level.length<=2000000);
    const get=evaluateMany(m,tests);
    const endpoints=level.map(t=>[get(m.high[t]),get(m.low[t])]);
    const matrix=tests.map((_,j)=>{
      const bit=BigInt(j);
      return endpoints.map(([hi,lo])=>((hi>>bit)&1n)-((lo>>bit)&1n));
    });
    const {chosen}=compress(matrix,w);
    const add=chosen.map(k=>tests[k]|pow(i));
    tests.push(...add);
  }
  const get=evaluateMany(m,tests);
  const active=get(live), packed=roots.map(col=>col.map(get));
  const rows=[];
  tests.forEach((_,i)=>{
    if ((active&pow(i))===0n) return;
    rows.push([1n,...packed.map(col=>col.reduce((n,bs)=>
      (n<<1n)+((bs>>BigInt(i))&1n),0n))]);
  });
  return compress(rows,w).chosen.map(i=>rows[i]);
}

function partition(p,c,w,fixed,restrict) {
  const m=new Binary();
  const xs=p.widths.map(n=>Array(n).fill(null));
  c.order.forEach((pair,i)=>{
    need(Array.isArray(pair) && pair.length===2);
    const [k,j]=pair;
    need(int(k,xs.length) && int(j,p.widths[k]));
    const z=p.widths[k]-1-j;
    need(xs[k][z]===null);
    if (i<c.split) xs[k][z]=(fixed>>i)&1;
    else if (restrict && restrict[0]==='%a'+k && pow(j)>BigInt(restrict[2])) xs[k][z]=0;
    else xs[k][z]=m.branch(i,0,1);
  });
  const [active,trace]=values(m,p,xs);
  return active===0 ? [] : local(m,active,trace,w);
}

function extraBits([op,n,args,_,dest],w) {
  if (['add','sub'].includes(op)) return w-n;
  if (op==='zext') return 0;
  if (op==='sext'||op==='trunc') return w-Math.min(n,dest);
  const c=args.find(s=>!s.startsWith('%'));
  if ((op==='mul' && c!==undefined)||(op==='shl' && !args[1].startsWith('%'))) return w-n;
  if (['and','or','xor'].includes(op)&&c!==undefined) {
    const a=BigInt(c);
    let k=1;
    while (k<n && ((a>>BigInt(k))&1n)===(a&1n)) k++;
    return w-k;
  }
  return w;
}

export function verify(p,c) {
  try {
    need(shape(p,'ops,ret,widths'));
    const ns=p.widths;
    need(Array.isArray(ns) && ns.length>0 && ns.length<=12 && ns.every(v=>int(v,65)&&v>0));
    need(Array.isArray(p.ops) && p.ops.length<=80);
    const d=1+ns.length+p.ops.length;
    const w=Math.max(...ns,...p.ops.flatMap(v=>[v[1],v[4]]));
    need(int(w,65) && w);
    const useBound=shape(c,'points,separators');
    need(useBound || shape(c,'order,points,separators,site,split'));
    need(Array.isArray(c.points) && c.points.length && c.points.length<=d);
    const basis=c.points.map(t=>sample(p,t));
    need(Array.isArray(c.separators) && c.separators.length===d);
    const h=c.separators.map(z=>{
      need(Array.isArray(z) && z.length===basis.length);
      return z.map(t=>readWord(t,w));
    });
    for (let i=0;i<basis.length;i++) {
      for (let j=0;j<basis.length;j++) {
        const dot=basis[i].reduce((s,x,k)=>s+x*h[k][j],0n)%pow(w);
        need(dot===(i===j?pow(w-1):0n));
      }
    }
    if (useBound) {
      const bound=p.ops.reduce((size,op)=>size+extraBits(op,w),w*(1+ns.length));
      return compress(basis,w).size===bound;
    }
    need(Array.isArray(c.order) && c.order.length===ns.reduce((a,b)=>a+b));
    need(int(c.split,7) && c.split<=c.order.length);
    const restrict=c.site===-1?null:infer(p,c.site);
    const projected=[];
    for (let i=0;i<2**c.split;i++) {
      projected.push(...partition(p,c,w,i,restrict));
    }
    return compress(basis,w).size===compress(projected,w).size;
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const q=JSON.parse(line);
      const pass=shape(q,'certificate,program') && verify(q.program,q.certificate);
      console.log(pass?'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}

export {compress, sample, readWord, partition, local};
