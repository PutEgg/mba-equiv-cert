#!/usr/bin/env node
// Separate MSB-first check of trace, single-site replacement and hit range.
// Integer arithmetic stays in BigInt until the final sizes or ranks.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary, compute, parseNumber, shape} from './verify_barrel.mjs';
import {domain} from './verify_count_cone.mjs';
import {local} from './trace_cut.mjs';
import {compress, readWord} from './verify_diagram_set.mjs';

function need(b) {
  if (!b) throw new Error('invalid trace bundle');
}
const array = Array.isArray;
const idx = (x,n) => Number.isSafeInteger(x) && x>=0 && x<n;
const paired = (p,site) => {
  need(shape(p,'ops,ret,widths') && array(p.ops) && p.ops.length<=256);
  need(array(p.widths) && p.widths.length && p.widths.length<=12);
  need(p.widths.every(w=>idx(w,65) && w));
  need(idx(site,p.ops.length) && p.ops[site][0]==='lshr');
  return {...p,ops:p.ops.map((op,j)=>j===site ? ['ashr',...op.slice(1)] : op)};
};

function evaluate(m,p,q,j,inputs) {
  const a=[], b=[];
  const [s,d,g]=compute(m,p,inputs,a), [t,e,h]=compute(m,q,inputs,b);
  const live=m.and(d,g), ok=m.and(e,h);
  let wrong=m.neg(ok);
  need(s.length===t.length);
  s.forEach((x,i)=>{ wrong=m.or(wrong,m.xor(x,t[i])); });
  return {live,bad:m.and(live,wrong),trace:[[1],...inputs,...a],observed:b[j]};
}

function columns(raw,n,w) {
  need(array(raw) && raw.length<=n);
  return raw.map(entries=>{
    need(array(entries) && entries.length && entries.length<=n);
    let last=-1;
    const col=Array(n).fill(0n);
    for (const item of entries) {
      need(array(item) && item.length===2);
      const [i,v]=item;
      need(idx(i,n) && i>last);
      col[i]=readWord(v,w);
      need(col[i]!==0n);
      last=i;
    }
    return col;
  });
}

function checkedSpace(rows,cols,w) {
  const size=compress(rows,w).size;
  const doubled=rows.map(r=>r.map(x=>2n*x));
  need(size-compress(doubled,w).size===rows.length);
  need(size+compress(cols,w).size===w*rows[0].length);
  return size;
}

function color(bound,kind,old,w,dim,evalPoint) {
  need(shape(bound,'normal,points') && array(bound.points) && bound.points.length<=old.length);
  const rows=bound.points.map(pt=>{
    const r=evalPoint(pt);
    need(r.bad===kind);
    return r.row;
  });
  const normals=columns(bound.normal,dim,w);
  need(normals.length+rows.length===old.length);
  const doubled=old.map(r=>r.map(x=>x+x));
  need(compress(doubled.concat(rows),w).size===compress(doubled,w).size+rows.length);
  const vectors=normals.map(n=>old.map(row=>{
    const x=BigInt.asUintN(w,row.reduce((z,t,i)=>z+t*n[i],0n));
    need(x===0n || x===(1n<<BigInt(w-1)));
    return x ? 1n : 0n;
  }));
  need(compress(vectors,1).size===normals.length);
  return {dim:rows.length,normals};
}

export function algebra(m,w,stats) {
  const modulus=1n<<BigInt(w), mask=modulus-1n;
  const done=new Set();
  let calls=0,terms=0;
  function add(map,id,v) {
    if (!id) return;
    const next=((map.get(id)??0n)+v)&mask;
    if (next===0n) map.delete(id);
    else map.set(id,next);
  }
  function check(guard,v) {
    if (!guard || !v.size) return;
    const key=guard+'|'+Array.from(v).sort((x,y)=>x[0]-y[0]).map(([i,a])=>i+':'+a).join(',');
    if (done.has(key)) return;
    calls++; terms+=v.size;
    need(calls<=2000000 && terms<=30000000);
    let top=Infinity;
    for (const id of v.keys()) top=Math.min(top,m.vars[id]);
    need(top!==Infinity);
    const guardAt=m.vars[guard];
    if (guardAt<top) {
      check(m.high[guard],v);
      check(m.low[guard],v);
    } else {
      // With equal guards use the high cofactor and the low-minus-high
      // difference. Terms on untouched nodes cancel in the difference.
      const high=new Map(),other=new Map();
      for (const [id,a] of v) {
        const atTop=m.vars[id]===top;
        const one=atTop?m.high[id]:id, zero=atTop?m.low[id]:id;
        add(high,one,a);
        if (guardAt===top) add(other,zero,a);
        else if (atTop) {
          add(other,zero,a);
          add(other,one,-a);
        }
      }
      check(guardAt===top?m.high[guard]:guard,high);
      check(guardAt===top?m.low[guard]:guard,other);
    }
    if (done.size>=50000) done.clear();
    done.add(key);
  }
  return (guard,words,cols)=>{
    for (const coeff of cols) {
      need(coeff.length===words.length);
      const map=new Map();
      coeff.forEach((z,k)=>{
        if (z===0n) return;
        const word=words[k];
        for (let j=word.length-1;j>=0;j--) {
          add(map,word[j],z);
          z=(2n*z)&mask;
        }
      });
      check(guard,map);
    }
    stats.calls+=calls; stats.terms+=terms;
    calls=0; terms=0;
  };
}

// Follow each count backwards to an actual parameter, if possible.
// A selected count or any operation other than zext stops the traversal.
function retained(p) {
  const widths=p.widths.slice();
  for (const [op,n,args] of p.ops) {
    if (!['shl','lshr','ashr'].includes(op)) continue;
    let v=args[1];
    while (v.startsWith('%t')) {
      const src=p.ops[Number(v.slice(2))];
      if (src[0]!=='zext') break;
      v=src[2][0];
    }
    if (v.startsWith('%a')) {
      const j=Number(v.slice(2));
      let m=0;
      while (2**m<n) m++;
      widths[j]=Math.min(widths[j],m);
    }
  }
  return widths;
}

function bound(p,plan) {
  need(array(plan) && plan.length===2);
  const [a,r]=plan, ns=p.widths;
  need(idx(a,ns.length) && idx(r,Math.min(ns[a],6)+1));
  const m=new Binary();
  let pos=0;
  const xs=ns.map(n=>Array.from({length:n},()=>m.branch(pos++,0,1)));
  const [,live,ok]=compute(m,domain(p),xs);
  const high=m.all(xs[a].slice(0,ns[a]-r).map(x=>m.neg(x)));
  need(m.all([live,ok,m.neg(high)])===0);
  return [a,r];
}

function fixedInputs(m,ns,arg,x) {
  const xs=ns.map(n=>Array(n));
  xs[arg]=parseNumber(String(x),ns[arg]);
  const variables=[];
  ns.forEach((n,i)=>{
    if (i===arg) return;
    for (let k=n-1;k>=0;--k) variables.push([i,k]);
  });
  const priority=([i,k])=>Number(!i && k===ns[i]-1);
  const d=Math.max(1,x);
  variables.sort((a,b)=>priority(b)-priority(a) || a[1]%d-b[1]%d || b[1]-a[1] || a[0]-b[0]);
  variables.forEach(([a,k],i)=>{xs[a][ns[a]-1-k]=m.branch(i,0,1);});
  return xs;
}

function audit(p,j,c) {
  const q=paired(p,j);
  const flagged=Object.hasOwn(c,'flag_extension');
  const prefix='base,colors,extension,extra,flag'+(flagged?',flag_extension':'');
  const keys=prefix+',order,points,split';
  const trim=shape(c,keys+',trim') && c.trim===true;
  const cuts=shape(c,'base,colors,cuts,extension,extra,flag'+(flagged?',flag_extension':'')+',points');
  const grouped=shape(c,prefix+',partition,points');
  need(shape(c,keys) || trim || cuts || grouped);
  const dim=p.widths.length+1+p.ops.length;
  const {order,split,points,extra,flag}=c;
  const n=p.widths.reduce((x,y)=>x+y);
  const pos=p.widths.map(w=>Array(w).fill(null));
  if (!cuts && !grouped) {
    need(array(order) && order.length===n && idx(split,Math.min(6,n)+1));

    order.forEach((x,i)=>{
      need(array(x) && x.length===2);
      const [a,b]=x;
      need(idx(a,pos.length) && idx(b,pos[a].length));
      const k=pos[a].length-1-b;
      need(pos[a][k]===null);
      pos[a][k]=i;
    });
  }
  need(array(points) && points.length && points.length<=dim);
  need(array(extra) && extra.length<=1 && array(flag) && flag.length<=1);
  function evalPoint(pt) {
    need(array(pt) && pt.length===p.widths.length);
    const values=p.widths.map((w,i)=>parseNumber(pt[i],w));
    const {live,bad,trace,observed}=evaluate(new Binary(),p,q,j,values);
    need(live===1 && idx(bad,2));
    const value=bits=>bits.reduce((t,x)=>t*2n+BigInt(x),0n);
    return {row:trace.map(value),bad,word:value(observed)};
  }
  const known=points.map(evalPoint);
  const w=Math.max(...p.widths,...p.ops.flatMap(op=>[op[1],op[4]]));
  const raw=known.map(t=>t.row);
  const base=columns(c.base,dim,w), next=columns(c.extension,dim+1,w);
  need(next.length<=1);
  const log_card=checkedSpace(raw,base,w);
  const lifted=known.concat(extra.map(evalPoint)).map(t=>t.row.concat(t.word));
  checkedSpace(lifted,base.map(r=>r.concat(0n)).concat(next),w);
  const k=raw.length;
  const answer={k,log_card,word:lifted.length,flag:k+flag.length,low:0,
                hits:known.reduce((s,r)=>s+r.bad,0),high:0,nodes:0,calls:0,terms:0};
  let pass,fail;
  if (c.colors===null) {
    need(!flagged && !flag.length);
  } else {
    need(array(c.colors) && c.colors.length===2 && (flagged || flag.length===1));
    const f=known.concat(flag.map(evalPoint)).map(t=>t.row.concat(BigInt(t.bad)));
    const dual=base.map(r=>r.concat(0n));
    [pass,fail]=c.colors.map((x,i)=>color(x,i,raw,w,dim,evalPoint));
    if (flagged) {
      const column=columns([c.flag_extension],dim+1,w)[0];
      need(column.at(-1)!==0n);
      checkedSpace(f,dual.concat([column]),w);
      for (const [bit,part] of [[0n,pass],[1n,fail]]) {
        const eq=column.slice(0,dim);
        eq[0]=BigInt.asUintN(w,eq[0]+bit*column.at(-1));
        part.normals.push(eq);
      }
    } else need(checkedSpace(f,dual,w)===log_card+w);
    answer.low=k-pass.dim;
    answer.high=fail.dim;
  }
  need(answer.low<=answer.hits && answer.hits<=answer.high);
  if (cuts) {
    local(p,j,c,w,base,next,pass,fail,algebra,answer);
    return answer;
  }
  const widths=trim ? retained(p) : p.widths;
  const [arg,bits]=grouped?bound(p,c.partition):[null,split];
  for (let s=0;s<2**bits;s++) {
    const m=new Binary();
    const inputs=grouped ? fixedInputs(m,p.widths,arg,s) : pos.map((bits,a)=>bits.map((i,k)=>{
      if (bits.length-1-k>=widths[a]) return 0;
      return i<split?(s>>i)&1:m.branch(i,0,1);
    }));
    const {live,bad,trace,observed}=evaluate(m,p,q,j,inputs);
    const check=algebra(m,w,answer);
    check(live,trace,base);
    check(live,[...trace,observed],next);
    if (c.colors===null) need(!bad);
    else {
      check(m.and(live,m.neg(bad)),trace,pass.normals);
      check(bad,trace,fail.normals);
    }
    answer.nodes=Math.max(answer.nodes,m.vars.length);
  }
  return answer;
}

export function verify(program,site,certificate) {
  try { return audit(program,site,certificate); }
  catch { return null; }
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const t=JSON.parse(line);
      need(shape(t,'certificate,program,site'));
      const answer=verify(t.program,t.site,t.certificate);
      console.log(answer?JSON.stringify(answer):'REJECTED');
    } catch { console.log('REJECTED'); }
  }
}

export {bound};
