#!/usr/bin/env node
// Return congruence plus a diagram of the complete count domain.
// Retain the transitive operand closure for every ordinary shift count.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {shape,verify as replay} from './verify_barrel.mjs';
import {readProgram} from './verify_congruence.mjs';

function orient(p) {
  return {...p,ops:p.ops.map(t=>t[0]==='mul' ?
    [t[0],t[1],t[2].slice().sort(),t[3],t[4]] : t)};
}

const ordinary=new Set(['shl','lshr','ashr']);

export function domain(p) {
  const todo=p.ops.filter(t=>ordinary.has(t[0])).map(t=>t[2][1]);
  const live=new Set();
  while (todo.length) {
    const ref=todo.pop();
    if (ref.startsWith('%t') && !live.has(ref)) {
      live.add(ref);
      todo.push(...p.ops[Number(ref.slice(2))][2]);
    }
  }
  const names=new Map(), ops=[];
  function rewrite(s) {
    if (!s.startsWith('%t')) return s;
    if (!names.has(s)) throw new Error('missing definition');
    return names.get(s);
  }
  for (const [i,[k,n,xs,flags,w]] of p.ops.entries()) {
    if (flags.length) throw new Error('flag');
    const id='%t'+i;
    if (live.has(id)) {
      names.set(id,'%t'+ops.length);
      ops.push([k,n,xs.map(rewrite),[],w]);
    } else if (ordinary.has(k)) {
      ops.push(['shl',n,['0',rewrite(xs[1])],[],0]);
    }
  }
  return {widths:p.widths,ops,ret:[1,'0']};
}

export function verify(a,b,c) {
  try {
    if (!shape(c,'order,point,split') || !Array.isArray(c.point) ||
        c.point.length<1 || c.point.length>12) return false;
    if (JSON.stringify(a.widths)!==JSON.stringify(b.widths) || a.ret[0]!==b.ret[0]) return false;
    // Check the original syntax including arities, signatures and flags.
    readProgram(a,c.point,new Map(),false);
    readProgram(b,c.point,new Map(),false);
    const names=new Map();
    const x=readProgram(orient(a),c.point,names,false);
    const y=readProgram(orient(b),c.point,names,false);
    if (x.value!==y.value) return false;
    return replay(domain(a),domain(b),{order:c.order,split:c.split});
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const t=JSON.parse(line);
      console.log(shape(t,'left,proof,right') && verify(t.left,t.right,t.proof)?'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}
