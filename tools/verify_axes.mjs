#!/usr/bin/env node
// Check additive variation one Boolean assignment at a time. The untouched
// core words are interpreted with the MSB-first decision diagram consumer.
// Concrete broadcasts on one admitted core assignment per stratum are
// independently re-evaluated on the original two functions.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,parseNumber,shape} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';
import {measure} from './verify_exposure.mjs';
import {partsOf,project,retract,rowsOf} from './verify_cofactors.mjs';

function need(x){if(!x)throw Error('invalid separation');}
const index=(v,n)=>Number.isInteger(v)&&v>=0&&v<n;
const integer=arr=>arr.reduce((x,b)=>2n*x+BigInt(b),0n);
const power=i=>1n<<BigInt(i);
const size=(rows,w)=>compress(rows,w).size;
const twice=rows=>rows.map(r=>r.map(v=>2n*v));

function legal(m,n,v) {
  const tab=new Map([[0,0n],[1,1n]]);
  const pos=t=>t<=1?n:m.vars[t];
  function sum(t) {
    if(tab.has(t))return tab.get(t);
    const contribution=j=>sum(j)*power(pos(j)-pos(t)-1);
    const r=contribution(m.high[t])+contribution(m.low[t]);
    tab.set(t,r);return r;
  }
  return sum(v)*power(pos(v));
}

export function variations(m,w,x,prog,view,{live,data}) {
  // A pair (a,b) represents the value on all-zero context and on this
  // broadcast. For a non-Boolean wire we only track their difference.
  const mask=power(w)-1n;
  const env=new Map(x.map((a,i)=>['%a'+i,a]));
  function get(s) {
    if(env.has(s)) return env.get(s);
    const u=BigInt(s);
    return {diff:0n,bits:(u===0n||u===mask)?[u,u]:null};
  }
  const result=[];
  prog.ops.forEach(([code,n,terms,fs],j)=>{
    need(!fs.length);
    const args=terms.map(get);
    const [u,v]=args;
    let bits=null,diff=0n;
    if(n===w&&['xor','and','or'].includes(code)&&u.bits&&v.bits) {
      bits=u.bits.map((r,i)=>{
        const s=v.bits[i];
        return code==='and'?r&s:code==='or'?r|s:r^s;
      });
      diff=(bits[1]-bits[0])&mask;
    } else if(n===w&&(code==='add'||code==='sub')) {
      diff=(u.diff+(code==='add'?v.diff:-v.diff))&mask;
    } else need(args.every(a=>!a.diff));
    env.set('%t'+j,{bits,diff});
    result.push(diff);
  });
  const value=get(prog.ret[1]).diff;
  if(view==='all') return {value,row:result};
  const row=[value];
  view.forEach(([here,n,t,ok],i)=>{
    need(!get(here).diff&&!get(ok).diff);
    const v=get(t).diff;
    if(v)need(n===w&&m.and(live,data[1+2*i][0])===live);
    row.push(0n,v);
  });
  return {value,row};
}

function read(m,a,b,xs,views) {
  const l=project(m,a,xs,views[0]);
  const r=project(m,b,xs,views[1]);
  need(l.live===r.live&&l.ret.length===r.ret.length);
  const hit=m.and(l.live,m.neg(m.eq(l.ret,r.ret)));
  return {l,r,hit,live:l.live};
}

function sample(a,b,views,t,kind) {
  need(Array.isArray(t)&&t.length===a.widths.length);
  const xs=t.map((s,i)=>parseNumber(s,a.widths[i]));
  const {l,r,hit,live}=read(new Binary(),a,b,xs,views);
  need(live===1);
  const left=[1n,...xs.map(integer),...l.data.map(integer)];
  const row=kind?left.concat([integer(r.ret)]):left.concat(r.data.map(integer));
  return {row,hit};
}

function independent(msg,exposure) {
  const {left:a,right:b,views,pivot,count,offsets}=msg;
  for(const prog of [a,b]) {
    need(shape(prog,"ops,ret,widths")&&Array.isArray(prog.ops)&&prog.ops.length<=256);
    need(Array.isArray(prog.widths)&&prog.widths.length>=3&&prog.widths.length<=9);
  }
  const n=a.widths.length,w=a.widths[0],mask=power(w)-1n;
  need(index(w,65)&&w&&b.widths.length===n&&Array.isArray(views)&&views.length===2);
  need(a.widths.concat(b.widths).every(z=>z===w));
  need(a.ops.concat(b.ops).every(z=>z[1]<=w&&z[4]<=w));
  need(index(pivot,n)&&index(count,n)&&count!==pivot);
  need(Array.isArray(offsets)&&offsets.length===2**(n-2)&&offsets[0]==='0');
  const m=new Binary();
  const xs=a.widths.map((_,j)=>Array.from({length:w},(_,i)=>
    j===count?m.branch(i,0,1):j===pivot?m.branch(w+i,0,1):0));
  const {live,l,r,hit}=read(m,a,b,xs,views);
  need(live&&(exposure||!hit));
  const vary=offsets.map((offset,j)=>{
    let pos=0;
    const ctx=xs.map((_,k)=>{
      if(k===pivot)return {bits:null,diff:integer(parseNumber(offset,w))};
      if(k===count)return {bits:null,diff:0n};
      const v=(j>>pos++)&1?mask:0n;
      return {bits:[0n,v],diff:v};
    });
    const p=variations(m,w,ctx,a,views[0],l);
    const q=variations(m,w,ctx,b,views[1],r);
    need(p.value===q.value);
    return [0n,...ctx.map(z=>z.diff),...p.row,...(exposure?[q.value]:q.row)];
  });
  const stats={contexts:offsets.length,nodes:0,cells:0,probes:0};
  const groups=[[],[]];
  for(const k of [0,1]) {
    const g=k?hit:m.and(live,m.neg(hit));
    if(!g)continue;
    const core=groups[k];
    const fields=[[1],...xs,...l.data,...(exposure?[r.ret]:r.data)];
    for(const fixed of partsOf(m,g,xs[count])) {
      const {rows,stats:t}=rowsOf(m,retract(m,fixed,fields),2*w);
      stats.cells++;stats.probes+=t.probes;
      core.push(...compress(rows,w).chosen.map(i=>rows[i]));
    }
    const base=core[core.length-1];
    for(const diff of vary.slice(1)) {
      const expected=base.map((x,j)=>(x+diff[j])&mask);
      const concrete=sample(a,b,views,expected.slice(1,n+1).map(String),exposure);
      need(concrete.hit===k&&expected.every((v,j)=>concrete.row[j]===v));
      core.push(concrete.row);
    }
  }
  stats.nodes=m.vars.length;
  const countAll=k=>(legal(m,2*w,k)*power((n-2)*w)).toString();
  return {stats,w,groups,stop:n+1+l.data.length,live:countAll(live),different:countAll(hit)};
}

export function audit(msg) {
  need(shape(msg,'count,left,mode,offsets,pivot,proof,right,views'));
  const {left:a,right:b,proof:p,views,mode}=msg;
  const exposure=mode==='exposure';
  need(exposure||mode==='transfer');
  const {stats,w,groups,stop,live,different}=independent(msg,exposure);
  function values(pts) {
    need(Array.isArray(pts)&&pts.length>0&&pts.length<=1024);
    need(new Set(pts.map(t=>t.join('/'))).size===pts.length);
    return pts.map(t=>sample(a,b,views,t,exposure));
  }
  let report;
  if(exposure) {
    need(shape(p,'high,low'));
    report=measure(w,groups);
    for(const key of ['low','high']) {
      const data=values(p[key]);
      need(data.length===report.k&&size(data.map(t=>t.row.slice(0,-1)),w)===report.volume);
      need(data.reduce((s,t)=>s+t.hit,0)===report[key]);
    }
  } else {
    need(shape(p,"joint,points,shared,source,target"));
    const trials=values(p.points).map(t=>t.row);
    function part(rows,label) {
      const s=size(rows,w);
      const choose=key=>{
        const ids=p[key];
        need(Array.isArray(ids)&&ids.length&&ids.every(j=>index(j,rows.length))&&new Set(ids).size===ids.length);
        return ids.map(i=>rows[i]);
      };
      const rank=s-size(twice(rows),w);
      need(choose(label).length===rank&&size(choose(label),w)===s);
      if(label==='joint')return [rank,s];
      need(size(choose("shared"),w)===s);
      const from=choose(label==='target'?'source':'target');
      return [rank,s,s-size(twice(rows).concat(from),w)];
    }
    const [joint,volume]=part(trials,'joint');
    need(volume===size(groups.flat(),w));
    const [source,left,add_source]=part(trials.map(r=>r.slice(0,stop)),'source');
    const [target,right,add_target]=part(trials.map(r=>r.slice(0,a.widths.length+1).concat(r.slice(stop))),'target');
    const shared=p.shared.length;
    need(shared===Math.max(source,target));
    report={source,target,joint,volume,left,right,add_source,add_target,shared};
  }
  return {stats,result:{...report,w,live,different}};
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch {console.log('REJECTED');}
  }
}
