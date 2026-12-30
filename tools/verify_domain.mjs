#!/usr/bin/env node
// A source-side legal count bounds the underlying zero-extended argument.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {verify as barrel} from './verify_barrel.mjs';

function check(ok) {
  if (!ok) throw new Error('invalid domain shortcut');
}

function fields(obj, keys) {
  return obj && typeof obj === 'object' && !Array.isArray(obj) &&
    Object.keys(obj).length===keys.length && keys.every(k => Object.hasOwn(obj,k));
}

function infer(left, site) {
  check(Number.isSafeInteger(site) && site >= 0 && site < left.ops.length);
  const [op, w, args] = left.ops[site];
  check(['lshr','ashr','shl'].includes(op) && Number.isInteger(w) && w >= 1 && w <= 64);
  const aliases = new Map(left.widths.map((_,i) => ['%a'+i,i]));
  for (let j=0; j<site; j++) {
    const [tag,,xs]=left.ops[j];
    if (tag==='zext' && xs.length===1 && aliases.has(xs[0])) {
      aliases.set('%t'+j,aliases.get(xs[0]));
    }
  }
  check(aliases.has(args[1]));
  const index=aliases.get(args[1]), width=left.widths[index];
  let capacity=1n;
  while (capacity < BigInt(w)) capacity *= 2n;
  check(Number.isInteger(width) && width>=1 && width<=64 && capacity < (1n << BigInt(width)));
  return ['%a'+index,width,(capacity-1n).toString()];
}

function rewrite(graph, [name,width,c]) {
  check(fields(graph, ['ops','widths','ret']) && Array.isArray(graph.ops) && graph.ops.length<80);
  const rename=new Map([[name,'%t0']]);
  function visit(v) {
    check(typeof v==='string');
    if (rename.has(v)) return rename.get(v);
    check(!v.startsWith('%t'));
    return v;
  }
  const ops=[['and',width,[name,c],[],0]];
  graph.ops.forEach((item,i) => {
    check(Array.isArray(item) && item.length===5 && Array.isArray(item[2]));
    ops.push([item[0],item[1],item[2].map(visit),item[3],item[4]]);
    rename.set('%t'+i,'%t'+(i+1));
  });
  check(Array.isArray(graph.ret) && graph.ret.length===2);
  return {ops,widths:graph.widths,ret:[graph.ret[0],visit(graph.ret[1])]};
}

export function verify(left,right,proof) {
  try {
    check(fields(proof,['site','order','split']));
    const mask=infer(left, proof.site);
    return barrel(rewrite(left,mask),rewrite(right,mask),{order:proof.order,split:proof.split});
  } catch {
    return false;
  }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const o=JSON.parse(line);
      console.log(fields(o,['left','right','proof']) && verify(o.left,o.right,o.proof) ?
        'VERIFIED':'REJECTED');
    } catch {
      console.log('REJECTED');
    }
  }
}

export { infer };
