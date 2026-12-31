#!/usr/bin/env node
// Prefix factor comparisons and a universally quantified product value.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,shape,verify as universal} from './verify_barrel.mjs';
import {readProgram} from './verify_congruence.mjs';

function requireOk(condition) {
  if (!condition) throw new Error('invalid product link');
}

export function replace(a,b,i,j,order,point) {
  requireOk(Array.isArray(point) && Array.isArray(order));
  requireOk(point.length>0 && point.length<12);
  const names = new Map();
  const x=readProgram(a,point,names,false), y=readProgram(b,point,names,false);
  const d=point.length;
  requireOk(a.ret[0]===b.ret[0] && String(a.widths)===String(b.widths));
  for (const [p,k] of [[a,i],[b,j]]) {
    requireOk(Number.isInteger(k) && k>=0 && k<p.ops.length);
    requireOk(p.ops[k][0]==='mul' && p.ops[k][4]===0);
  }
  const n = a.ops[i][1];
  requireOk(b.ops[j][1]===n);
  if (x.results[i][1]!==y.results[j][1]) {
    // Read both prefixes on one set of distinct input bits. All obligations
    // here precede the positions replaced below.
    const m = new Binary();
    const ns=a.widths, xs=ns.map(w=>Array(w).fill(null));
    for (const [level,pair] of order.entries()) {
      requireOk(Array.isArray(pair) && pair.length===2 && pair.every(Number.isInteger));
      const [arg,k]=pair;
      if (arg===d) continue;
      const pos=ns[arg]-1-k;
      requireOk(xs[arg][pos]===null);
      xs[arg][pos]=m.branch(level,0,1);
    }
    requireOk(xs.every(v=>v.every(z=>z!==null)));
    const factors=(p,k)=>p.ops[k][2].map(v=>compute(m,
      {widths:ns,ops:p.ops.slice(0,k),ret:[n,v]},xs));
    const [s,t]=factors(a,i),[u,v]=factors(b,j);
    const live=s[1];
    requireOk(live!==0 && !m.and(live,m.neg(m.all([s[2],u[1],u[2]]))));
    const match=(q,r)=>q[0].every((bit,l)=>m.and(live,bit)===m.and(live,r[0][l]));
    requireOk((match(s,u)&&match(t,v))||(match(s,v)&&match(t,u)));
  }
  const relax=(p,k)=>({...p,widths:p.widths.concat([n]),ops:p.ops.map((t,r)=>
    r===k?['or',n,['0','%a'+d],[],0]:t)});
  return [relax(a,i),relax(b,j)];
}

// The affine relation is in the ambient ring. A narrow product cannot
// use this shortcut after zero extension.
export function restore(row,p,k,base,w) {
  const [,n,ts]=p.ops[k];
  if (n!==w) return;
  const lit=ts.findIndex(s=>/^\d+$/.test(s));
  if (lit<0) return;
  const other=ts[1-lit], z=Number(other.slice(2));
  const value=other.startsWith('%a')?row[1+z]:
    other.startsWith('%t')?row[base+z]:BigInt(other);
  row[base+k]=BigInt.asUintN(w,value*BigInt(ts[lit]));
}

export function verify(a,b,c) {
  try {
    requireOk(shape(c,'cut,order,point,split') && Array.isArray(c.cut) && c.cut.length===2);
    const [p,q]=replace(a,b,...c.cut,c.order,c.point);
    return universal(p,q,{order:c.order,split:c.split,guarded:true});
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const v=JSON.parse(line);
      console.log(shape(v,'left,proof,right') && verify(v.left,v.right,v.proof)?'VERIFIED':'REJECTED');
    } catch { console.log('REJECTED'); }
  }
}
