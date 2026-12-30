#!/usr/bin/env node
// Independent word congruence check. Forms use a modular coefficient vector
// with a constant at position zero and an interned coordinate per opaque term.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape,verify as barrel} from './verify_barrel.mjs';

function demand(x) {
  if (!x) throw new Error('invalid word proof');
}

export function readProgram(p,point,atoms,project) {
  const negatedPower=new Map();
  demand(shape(p,'ops,ret,widths') && Array.isArray(p.widths));
  demand(p.widths.length===point.length && p.widths.every(w=>Number.isInteger(w) && 1<=w && w<=64));
  const xs=p.widths.map((n,i)=>parseNumber(point[i],n));
  const [,live,guards]=compute(new Binary(),p,xs);
  demand(live===1 && guards===1 && p.ops.every(op=>op[3].length===0));

  function pack(coeff) {
    while (coeff.length && coeff.at(-1)===0n) coeff.pop();
    return coeff.join('.');
  }
  function atom(name) {
    if (!atoms.has(name)) atoms.set(name,atoms.size+1);
    const values=new Array(atoms.get(name)+1).fill(0n);
    values[values.length-1]=1n;
    return values;
  }
  const terms=new Map(), shifts=new Set(), masks=new Map(), results=[];
  p.widths.forEach((w,i)=>terms.set('%a'+i,atom('input/'+i+'/'+w)));
  function get(t) {
    if (terms.has(t)) return terms.get(t);
    return t==='0'?[]:[BigInt(t)];
  }
  for (let i=0;i<p.ops.length;i++) {
    const [op,n,operands,,cast]=p.ops[i];
    const arg=operands.map(get);
    const keys=arg.map(a=>pack(a.slice()));
    const result='%t'+i;
    let vector;
    if (['lshr','ashr','shl'].includes(op) && terms.has(operands[1])) shifts.add(n+'/'+keys[1]);
    const j=operands.findIndex(t=>!terms.has(t));
    const lit=j<0?null:BigInt(operands[j]);
    const all=(1n<<BigInt(n))-1n;
    const token=()=>n+'/'+keys[1];
    if (project && op==='trunc') {
      vector=arg[0].map(x=>BigInt.asUintN(cast,x));
    } else if (project && op==='zext') {
      vector=atom('lift/'+n+'/'+cast+'/'+keys[0]);
    } else if (project && op==='shl' && j===0 && terms.has(operands[1])) {
      vector=atom('power/'+token()).map(c=>BigInt.asUintN(n,c*lit));
      if (lit===all) negatedPower.set(result,token());
    } else if (project && op==='ashr' && negatedPower.get(operands[0])===token()) {
      vector=[all];
    } else if (project && op==='xor' && lit===all) {
      vector=arg[1-j].map(x=>BigInt.asUintN(n,-x));
      vector[0]=BigInt.asUintN(n,(vector[0]??0n)-1n);
    } else if (project && op==='cmp_eq' && keys[0]===keys[1]) {
      vector=[1n];
    } else if (project && op==='and' && keys[0]===keys[1]) {
      vector=arg[0];
    } else if (project && op==='and' && keys.includes(all.toString())) {
      vector=arg[1-keys.indexOf(all.toString())];
    } else if (project && op==='and' && lit && (lit & (lit+1n))===0n) {
      const small=lit.toString(2).length;
      vector=atom('lift/'+small+'/'+n+'/'+pack(arg[1-j].map(x=>x&lit)));
    } else if (op==='add' || op==='sub') {
      const k=op==='sub'?-1n:1n;
      const a=arg[0], b=arg[1];
      vector=Array.from({length:Math.max(a.length,b.length)},(_,j)=>
        BigInt.asUintN(n,(a[j]??0n)+k*(b[j]??0n)));
    } else if (op==='mul' && operands.some(t=>!terms.has(t))) {
      const j=terms.has(operands[0])?1:0;
      const factor=BigInt(operands[j]);
      vector=arg[1-j].map(x=>BigInt.asUintN(n,x*factor));
    } else if (op==='shl' && !terms.has(operands[1])) {
      const step=BigInt(operands[1]);
      vector=arg[0].map(x=>BigInt.asUintN(n,x<<step));
    } else {
      if (op==='ashr' && operands[1]===String(n-1)) masks.set(result,keys[0]);
      let signature=[op,n,cast,...keys];
      if (op==='and') {
        for (const j of [0,1]) {
          if (masks.get(operands[j])===keys[1-j]) signature=['smin',n,0,keys[1-j],''];
        }
      }
      vector=atom(JSON.stringify(signature));
    }
    results.push([cast||n,pack(vector)]);
    terms.set(result,vector);
  }
  return {results,shifts,value:pack(get(p.ret[1]).slice())};
}

export function verify(a,b,c) {
  try {
    demand(c && Array.isArray(c.point) && c.point.length>=1 && c.point.length<=12);
    const universe=new Map();
    const project=shape(c,'point,projection') && c.projection===true;
    const l=readProgram(a,c.point,universe,project);
    const r=readProgram(b,c.point,universe,project);
    demand(JSON.stringify(a.widths)===JSON.stringify(b.widths) && a.ret[0]===b.ret[0]);
    if (shape(c,'point') || project) return l.value===r.value && [...r.shifts].every(k=>l.shifts.has(k));
    demand(shape(c,'cuts,order,point,split') && Array.isArray(c.cuts));
    demand(c.cuts.length && c.cuts.length+a.widths.length<=12);
    const ns=a.widths.slice(), left=a.ops.slice(), right=b.ops.slice();
    for (const pair of c.cuts) {
      demand(Array.isArray(pair) && pair.length===2 && pair.every(Number.isInteger));
      const [i,j]=pair;
      demand(left[i][0]==='mul' && right[j][0]==='mul');
      const [w,v]=l.results[i], [z,u]=r.results[j];
      demand(w===z && v===u);
      const input=['%a'+ns.length,'0'];
      left[i]=['or',w,input,[],0];
      right[j]=['or',w,input,[],0];
      ns.push(w);
    }
    return barrel({widths:ns,ops:left,ret:a.ret},{widths:ns,ops:right,ret:b.ret},
                  {order:c.order,split:c.split});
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
