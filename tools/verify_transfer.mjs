#!/usr/bin/env node
// Check the two observations and their union on the intersection of domains.
// Here we append the original computation after the optimized computation.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {replace,restore} from './verify_factor.mjs';
import {bound} from './verify_trace.mjs';
import {shape} from './verify_barrel.mjs';
import {partition,sample,compress} from './verify_diagram_set.mjs';

function need(b) { if (!b) throw Error('invalid certificate'); }
const integer = (i,n) => Number.isInteger(i) && i>=0 && i<n;
const twice = rows => rows.map(row=>row.map(x=>x+x));
function concatenate(first,second) {
  const start=first.ops.length;
  const extra=second.ops.map(([op,n,args,flags,w],i)=>{
    const operands=args.map(t=>{
      if (!t.startsWith('%t')) return t;
      const j=Number(t.slice(2));
      need(integer(j,i) && '%t'+j===t);
      return '%t'+(start+j);
    });
    return [op,n,operands,flags,w];
  });
  return {widths:first.widths,ret:first.ret,ops:[...first.ops,...extra]};
}

function adapt(a,b,mode,w,order,witness) {
  need(Array.isArray(mode));
  if (!mode.length) return [b,a];
  const [style,i,v]=mode;
  need(mode.length===3);
  if (style==='factor') {
    const [p,q]=replace(a,b,i,v,order,witness);
    return [q,p];
  }
  if(style==='count') {
    bound(a,[i,v]);
    return [b,a];
  }
  if(style==='unit') {
    need(integer(i,a.widths.length) && a.widths[i]===w);
    need(typeof v==='string' && /^[1-9][0-9]{0,19}$/.test(v));
    const t=BigInt(v), mod=1n<<BigInt(w);
    need(t<mod && (t&1n)===1n);
    let u=1n;
    for (let bits=1;bits<w;bits*=2) u=BigInt.asUintN(w,u*(2n-t*u));
    need((u*t)%mod===1n);
    const x='%a'+i;
    const change=p=>({...p,ops:p.ops.map(instruction=>{
      const [op,n,terms,fs,m]=instruction;
      if(!terms.includes(x)) return instruction;
      const k=terms[0]===x?1:0;
      need(op==='mul' && n===w && m===0 && fs.length===0 && /^\d+$/.test(terms[k]));
      const args=terms.slice();
      args[k]=String((BigInt(terms[k])*u)%mod);
      return [op,n,args,fs,m];
    })});
    return [change(b),change(a),u];
  }
  need(style==='product' && a.widths.length<12);
  const cut=(p,j)=>{
    need(integer(j,p.ops.length));
    const [op,n,terms,flags,m]=p.ops[j];
    need(op==='mul' && flags.length===0 && m===0);
    const origin=x=>{
      if(x.startsWith('%a')) return n+':'+x;
      need(/^%t[0-9]+$/.test(x));
      const k=Number(x.slice(2));
      need(integer(k,j));
      const [o,len,args,fs,end]=p.ops[k];
      need(o==='zext' && args[0].startsWith('%a') && !fs.length && end===n);
      return len+':'+args[0];
    };
    const label=terms.map(origin).sort().join(',');
    const ops=p.ops.slice();
    ops[j]=['or',n,['%a'+p.widths.length,'0'],[],0];
    return [n+'/'+label,{...p,ops,widths:p.widths.concat([n])}];
  };
  const [s,l]=cut(a,i),[t,r]=cut(b,v);
  need(s===t);
  return [r,l];
}

function positions(ns,k,x) {
  const pairs=[];
  for(let j=0;j<ns.length;j++) if(j!==k) {
    for(let b=0;b<ns[j];b++) pairs.push([j,b]);
  }
  const metric=([a,b])=>[a===0&&b===ns[0]-1?0:1,b%Math.max(1,x),-b,a];
  pairs.sort((u,v)=>{
    const l=metric(u),r=metric(v);
    for(let j=0;j<l.length;j++) if(l[j]!==r[j]) return l[j]-r[j];
    return 0;
  });
  return Array.from({length:ns[k]},(_,i)=>[k,i]).concat(pairs);
}

export function audit(a,b,c,columns=null) {
  need(shape(c,'cut,joint,mode,order,points,shared,source,split,target'));
  for (const p of [a,b]) {
    need(shape(p,'ops,ret,widths') && Array.isArray(p.widths) && Array.isArray(p.ops));
    need(p.widths.length && p.widths.length<=12 && p.widths.every(n=>integer(n,65)&&n));
    need(p.ops.length<=80);
  }
  need(String(a.widths)===String(b.widths));
  need(Array.isArray(c.shared) && c.shared.length>0);
  const t=a.widths.length+1;
  const points=c.points;
  need(Array.isArray(points) && points.length && points.length<=384);
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(z=>[z[1],z[4]]));
  const [first,second,scale]=adapt(a,b,c.mode,w,c.order,points[0]);
  const joint=concatenate(first,second);
  const special=c.mode[0]==='count';
  if (special) need(c.split===c.mode[2]);
  need(integer(w,65) && w);
  const bits=joint.widths.reduce((v,x)=>v+x,0);
  need(Array.isArray(c.order)&&c.order.length===(special?0:bits)&&integer(c.split,Math.min(bits,6)+1));
  need(Array.isArray(c.cut)&&c.cut.length===2**c.split&&c.cut.every(x=>x===0||x===1));
  if (columns!==null) {
    need(Array.isArray(columns) && columns.length===2);
    for(const [j,prog] of [a,b].entries()){
      const keep=columns[j];
      need(Array.isArray(keep) && keep.every((i,k)=>integer(i,prog.ops.length) && (!k || i>keep[k-1])));
    }
  }
  const view=(r,j)=>columns===null?r:r.slice(0,t).concat(columns[j].map(i=>r[t+i]));
  const x=points.map(p=>view(sample(a,p),0)), y=points.map(p=>view(sample(b,p),1));
  need(new Set(points.map(p=>p.join('/'))).size===points.length);
  const all=y.map((row,j)=>row.concat(x[j].slice(t)));
  const select=(key,rows)=>{
    const indices=c[key];
    need(Array.isArray(indices)&&indices.every(j=>integer(j,rows.length)));
    need(new Set(indices).size===indices.length);
    return indices.map(j=>rows[j]);
  };
  const volume=rows=>compress(rows,w).size;
  need(c.joint.length===volume(all)-volume(twice(all)));
  const basis=[], restricted=[[],[]];
  for(let i=0;i<c.cut.length;i++) {
    const call=special?{split:c.split,order:positions(joint.widths,c.mode[1],i)}:c;
    const restrict=special?['%a'+c.mode[1],null,(2**c.split)-1]:null;
    const rows=partition(joint,call,w,i,restrict);
    for(const row of rows) {
      if (['factor','product'].includes(c.mode[0])) row.splice(t,1);
      if (c.mode[0]==='factor') {
        restore(row,b,c.mode[2],t,w);
        restore(row,a,c.mode[1],t+b.ops.length,w);
      }
      if (scale!==undefined) {
        const j=1+c.mode[1];
        row[j]=BigInt.asUintN(w,row[j]*scale);
      }
      const pos=t+b.ops.length;
      need(row.length===pos+a.ops.length);
      const l=view(row.slice(0,t).concat(row.slice(pos)),0), r=view(row.slice(0,pos),1);
      basis.push(r.concat(l.slice(t)));
      const k=c.cut[i];
      restricted[k].push(k?r:l);
    }
  }
  // Row reduction over the local ring selects a smallest generating
  // subfamily. Check sizes again by comparing the doubled modules.
  const total=volume(basis);
  const k=total-volume(twice(basis));
  need(c.joint.length===k && volume(select('joint',all))===total);
  const reduce=(rows,key,other,r)=>{
    const val=compress(rows,w), sub=twice(rows);
    const subSize=volume(sub);
    const n=val.size-subSize;
    need(n===val.chosen.length && n===c[key].length && n>0);
    need(volume(select(key,rows))===val.size && volume(select('shared',rows))===val.size);
    const more=val.size-volume(sub.concat(select(other,rows)));
    const part=volume(sub.concat(r))-subSize;
    return [val.size,n,more,part];
  };
  const [left,source,add_source,px]=reduce(x,'source','target',restricted[0]);
  const [right,target,add_target,py]=reduce(y,'target','source',restricted[1]);
  const shared=c.shared.length;
  const lower=Math.max(source,target,source+target-px-py);
  need(lower<=shared && shared<=Math.min(k,source+add_target,target+add_source));
  return {w,source,target,joint:k,lower,shared,add_target,add_source,volume:total,left,right};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const q=JSON.parse(line);
      need(shape(q,'left,proof,right'));
      console.log(JSON.stringify(audit(q.left,q.right,q.proof)));
    } catch { console.log('REJECTED'); }
  }
}
