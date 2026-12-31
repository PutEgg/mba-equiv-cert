#!/usr/bin/env node
// Prefix representatives, starting at the all-ones suffix. Columns
// which have already become constant contribute only a translation.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,parseNumber,shape} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';

function need(x) {if(!x) throw Error("invalid cofactor certificate");}
const ok=(i,n)=>Number.isInteger(i)&&i>=0&&i<n;
const pow=i=>1n<<BigInt(i);
const word=a=>a.reduce((x,y)=>2n*x+BigInt(y),0n);
const twice=rows=>rows.map(r=>r.map(x=>2n*x));

export function project(m,p,xs,view) {
  const trace=[];
  const [ret,v,h]=compute(m,p,xs,trace,512);
  const live=m.and(v,h);
  if(view==='all') return {live,ret,data:trace};
  need(Array.isArray(view)&&view.length<=256);
  const env=new Map(xs.map((x,i)=>['%a'+i,x]));
  trace.forEach((x,i)=>env.set('%t'+i,x));
  function get(t,n) {
    need(ok(n,65)&&n);
    if(!env.has(t)) return parseNumber(t,n);
    const r=env.get(t);
    need(r.length===n);return r;
  }
  const data=[ret];
  for(const e of view) {
    need(Array.isArray(e)&&e.length===4);
    const [here,n,t,valid]=e;
    const active=m.and(get(here,1)[0],get(valid,1)[0]);
    data.push([active],get(t,n).map(x=>m.and(x,active)));
  }
  return {live,ret,data};
}

export function evaluate(m,a,b,xs,views) {
  const x=project(m,a,xs,views[0]), y=project(m,b,xs,views[1]);
  need(x.ret.length===y.ret.length && x.live===y.live);
  const live=x.live;
  for(let i=0;i<x.ret.length;i++) need(m.and(live,m.xor(x.ret[i],y.ret[i]))===0);
  return {live,x:x.data,y:y.data,ret:y.ret};
}

function probes(m,roots,bits) {
  const origin=pow(bits)-1n;
  const points=[origin];
  const seen=new Set();
  let work=0;
  // The slot index identifies the output bit(s) using a given root.
  // Keep indices explicitly. A dropped entry is a terminal.
  const worklist=[[roots.map((v,i)=>[v,i]),origin]];
  while(worklist.length) {
    const [cur,p]=worklist.pop();
    if(cur.length===0) continue;
    const k=cur.map(([v,i])=>v+'.'+i).join(':');
    if(seen.has(k)) continue;
    seen.add(k);
    work+=cur.length;
    need(work<=2000000&&seen.size<=50000);
    const top=cur.reduce((j,[v])=>Math.min(j,m.vars[v]),bits);
    need(top<bits && (p&pow(top))!==0n);
    const cleared=p^pow(top);
    points.push(cleared);
    for(const [child,tag] of [[m.low,cleared],[m.high,p]]) {
      const next=[];
      for(const [v,i] of cur) {
        const t=m.vars[v]===top?child[v]:v;
        if(t>1) next.push([t,i]);
      }
      worklist.push([next,tag]);
    }
  }
  return points;
}

export function rowsOf(m,signals,bits) {
  const roots=[...new Set(signals.flat().filter(v=>v>=2))];
  const pts=probes(m,roots,bits);
  const cols=Array(bits).fill(0n);
  for(let i=0;i<bits;i++) {
    let z=0n;
    const bit=pow(i);
    for(let j=pts.length-1;j>=0;j--) z=2n*z+(pts[j]&bit?1n:0n);
    cols[i]=z;
  }
  const memo=new Map([[0,0n],[1,pow(pts.length)-1n]]);
  function evalNode(v) {
    if(!memo.has(v)){
      const selected=cols[m.vars[v]];
      const value=(selected&evalNode(m.high[v]))|(~selected&evalNode(m.low[v]));
      memo.set(v,value);
      need(memo.size*pts.length<=400000000);
    }
    return memo.get(v);
  }
  const data=signals.map(col=>{
    const map=new Map();
    col.forEach((v,j)=>{
      if(v) map.set(v,(map.get(v)||0n)+pow(col.length-1-j));
    });
    return Array.from(map,([v,n])=>[evalNode(v),n]);
  });
  const live=evalNode(signals[0][0]);
  const rows=[];
  pts.forEach((v,j)=>{
    const bit=pow(j);
    if(!(live&bit)) return;
    const row=data.map(parts=>{
      let val=0n;
      for(const [set,k] of parts) if(bit&set) val+=k;
      return val;
    });
    rows.push(row);
  });
  return {rows,stats:{nodes:m.vars.length,probes:pts.length,live:rows.length}};
}

export function partsOf(m,g,bits) {
  let groups=[g];
  for (const t of bits) {
    const next=[];
    for(const h of groups) {
      const low=m.and(h,m.neg(t)), high=m.and(h,t);
      if(low) next.push(low);
      if(high) next.push(high);
    }
    need(next.length<=128);
    groups=next;
  }
  return groups;
}

// Pull each signal back by the same retraction onto a nonempty cell.
// An infeasible edge is replaced by its sibling. Free levels are unchanged.
export function retract(m,mask,signals) {
  need(mask!==0);
  const memo=new Map();
  function pull(g,f) {
    if(g===1 || f<2) return f;
    const k=g*524288+f;
    if(memo.has(k)) return memo.get(k);
    const i=Math.min(m.vars[g],m.vars[f]);
    const co=(v,arr)=>m.vars[v]===i?arr[v]:v;
    const a=co(g,m.low), b=co(g,m.high);
    const lo=()=>pull(a,co(f,m.low));
    const hi=()=>pull(b,co(f,m.high));
    const v=a&&b?m.branch(i,lo(),hi()):a?lo():hi();
    memo.set(k,v);
    need(memo.size<=2000000);
    return v;
  }
  return signals.map(col=>col.map(f=>pull(mask,f)));
}

function globalRows(a,b,views,order,split,cut,w,fiber) {
  const n=a.widths.reduce((r,s)=>r+s);
  need(Array.isArray(order)&&order.length===n&&ok(split,Math.min(n,6)+1));
  need(Array.isArray(cut)&&(cut.length===1||cut.length===2)&&cut.every(k=>k===0||k===1));
  const stats={nodes:0,probes:0,live:0,cells:0};
  const rows=[],parts=[[],[]];
  for(let fixed=0;fixed<2**split;fixed++) {
    const m=new Binary(),xs=a.widths.map(d=>Array(d).fill(null));
    order.forEach((t,j)=>{
      need(Array.isArray(t)&&t.length===2);
      const [i,r]=t;
      need(ok(i,xs.length)&&ok(r,xs[i].length));
      const k=xs[i].length-1-r;
      need(xs[i][k]===null);
      xs[i][k]=j<split?(fixed>>j)&1:m.branch(j,0,1);
    });
    const {live,x,y,ret}=evaluate(m,a,b,xs,views);
    need(cut.length===1||ret.length===1);
    need(Number.isInteger(fiber)&&fiber>=-2&&fiber<x.length);
    const select=fiber<0?[]:x[fiber];
    const guards=cut.length===1?[live]:[m.and(live,m.neg(ret[0])),m.and(live,ret[0])];
    guards.forEach((g,k)=>{
      if(!g) return;
      // Place target before source. The ordering is immaterial to the module.
      const terms=[[live],...xs,...y,...x];
      for(const mask of partsOf(m,g,select)) {
        stats.cells++;
        const signals=fiber===-1?terms.map(t=>t.map(v=>m.and(mask,v))):retract(m,mask,terms);
        const result=rowsOf(m,signals,n);
        stats.probes+=result.stats.probes;
        stats.live+=result.stats.live;
        const chosen=compress(result.rows,w).chosen;
        const pivot=xs.length+1;
        for (const index of chosen) {
          const r=result.rows[index];
          rows.push(r);
          parts[cut[k]].push(cut[k]?r.slice(0,pivot+y.length):r.slice(0,pivot).concat(r.slice(pivot+y.length)));
        }
      }
    });
    stats.nodes=Math.max(stats.nodes,m.vars.length);
  }
  need(rows.length>0);
  return {rows,stats,parts};
}

export function audit(msg) {
  need(shape(msg,'left,proof,right,views'));
  const {left:a,right:b,views,proof:c}=msg;
  need(shape(c,'cut,fiber,joint,order,points,shared,source,split,target'));
  need(Array.isArray(views)&&views.length===2);
  for (const p of [a,b]) {
    need(shape(p,'ops,ret,widths')&&Array.isArray(p.widths)&&Array.isArray(p.ops));
    need(p.widths.length&&p.widths.length<=12&&p.widths.every(n=>ok(n,65)&&n));
  }
  need(a.widths.length===b.widths.length&&a.widths.every((v,i)=>b.widths[i]===v));
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(z=>[z[1],z[4]]));
  need(ok(w,65)&&w);
  need(Array.isArray(c.points)&&c.points.length>0&&c.points.length<=1024);
  const first=[],second=[],both=[];
  for (const t of c.points) {
    need(Array.isArray(t)&&t.length===a.widths.length);
    const xs=t.map((s,i)=>parseNumber(s,a.widths[i]));
    const {live,x,y}=evaluate(new Binary(),a,b,xs,views);
    need(live===1);
    const head=[1n,...xs.map(word)];
    first.push(head.concat(x.map(word)));
    second.push(head.concat(y.map(word)));
    both.push(head.concat(y.map(word),x.map(word)));
  }
  need(new Set(c.points.map(t=>t.join('/'))).size===c.points.length);
  const choose=(data,ids)=>{
    need(Array.isArray(ids)&&ids.length&&ids.every(i=>ok(i,data.length))&&new Set(ids).size===ids.length);
    return ids.map(i=>data[i]);
  };
  const size=rows=>compress(rows,w).size;
  function projection(rows,key,rev) {
    const vol=size(rows);
    const doubled=twice(rows);
    const k=vol-size(doubled);
    need(choose(rows,key).length===k&&size(choose(rows,key))===vol);
    need(size(choose(rows,c.shared))===vol);
    return [k,vol,vol-size(doubled.concat(choose(rows,rev)))];
  }
  const [source,left,add_source]=projection(first,c.source,c.target);
  const [target,right,add_target]=projection(second,c.target,c.source);
  const kept=choose(both,c.joint);
  const volume=size(kept), joint=volume-size(twice(kept));
  need(joint===kept.length&&size(both)===volume);
  const {rows,stats,parts}=globalRows(a,b,views,c.order,c.split,c.cut,w,c.fiber);
  need(volume===size(rows));
  const cost=(space,part)=>size(space)-size(twice(space).concat(part));
  const shared=c.shared.length;
  const lower=Math.max(source,target,cost(first,parts[0])+cost(second,parts[1]));
  need(lower<=shared&&shared<=Math.min(joint,source+add_target,target+add_source));
  return {result:{w,source,target,joint,lower,shared,add_target,add_source,volume,left,right},stats};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch {console.log('REJECTED');}
  }
}
