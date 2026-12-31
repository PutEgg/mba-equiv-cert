#!/usr/bin/env node
// Independent replay with separate failure/pass regions. Overapproximate
// the product, or bijectively reparameterize one input. Require both
// extreme suites and the two extra ranks on the original domain.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {shape} from './verify_barrel.mjs';
import {regions,measure,sample,confirm} from './verify_exposure.mjs';

function need(x) {if(!x) throw Error("unsupported relaxation");}
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ref=k=>'%t'+k;
const variable=t=>/^%[at]/.test(t);
const literal=t=>/^(?:0|[1-9][0-9]*)$/.test(t);
const arg=k=>'%a'+k;

function adjusted(a,b,i,slot,h,factor) {
  const n=a.ops[i][1];
  need(n===a.ops[h][1] && a.ops[h][3].length===0);
  const ops=b.ops.slice(0,i);
  // Distribute the factor over the difference, then add the free value.
  // Intervening target instructions can still read the arithmetic shift.
  const delta=['sub',n,[ref(h),ref(i)],[],0];
  ops.push(a.ops[h],delta,['mul',n,[factor,ref(i+1)],[],0],
           slot,['add',n,[ref(i+2),ref(i+3)],[],0]);
  const fix=v=>v.startsWith('%t')&&Number(v.slice(2))>=i?ref(Number(v.slice(2))+4):v;
  for (const [op,w,args,flags,r] of b.ops.slice(i+1)) ops.push([op,w,args.map(fix),flags,r]);
  return {...b,ops,ret:[b.ret[0],fix(b.ret[1])]};
}

function transform(a,b,cut) {
  need(Array.isArray(cut)&&cut.length===2&&cut.every(Number.isInteger));
  const [i,j]=cut;
  need(i>=0&&i<Math.min(a.ops.length,b.ops.length)&&equal(a.ops[i],b.ops[i]));
  const [op,n,xs,flags,d]=a.ops[i];
  need(!flags.length&&!d);
  const err=[];
  for(let k=0;k<i;k++) if(!equal(a.ops[k],b.ops[k])) err.push(k);
  let lhs={...a,ops:[...a.ops]},rhs={...b,ops:[...b.ops]};
  if(op==='mul') {
    need(j===-1&&a.widths.length<12);
    const slot=['or',n,[arg(a.widths.length),'0'],[],0];
    lhs.ops[i]=rhs.ops[i]=slot;
    if(err.length!==0) {
      need(err.length===1);
      const h=err[0], ins=a.ops[h];
      need(ins[0]==='lshr'&&equal(b.ops[h],['ashr',...ins.slice(1)]));
      const word=ins[2][0];
      if(!literal(word)||BigInt(word)>=(1n<<BigInt(ins[1]-1))) {
        const t=xs.indexOf(ref(h));
        need(t>=0&&literal(xs[1-t]));
        rhs=adjusted(a,b,i,slot,h,xs[1-t]);
      }
    }
    lhs.widths=rhs.widths=a.widths.concat(n);
  } else {
    need((op==='add'||op==='sub')&&err.length===0&&(j===0||j===1));
    const x=xs[j];
    need(a.widths.some((_,k)=>arg(k)===x));
    for(const p of [a,b]) {
      const uses=p.ops.flatMap(t=>t[2]).filter(z=>z===x);
      need(uses.length===1&&p.ret[1]!==x);
    }
    lhs.ops[i]=rhs.ops[i]=['or',n,[x,'0'],[],0];
  }
  return [lhs,rhs];
}

function project(a,cols,cut,row,w) {
  const [i,j]=cut;
  const [op,n,args]=a.ops[i];
  const inputs=row.slice(0,1+a.widths.length);
  const all=row.slice(inputs.length+Number(j===-1),-1);
  function get(v) {
    if(!variable(v)) return BigInt(v);
    return v[1]==='a'?inputs[1+Number(v.slice(2))]:all[Number(v.slice(2))];
  }
  if(op==='mul') {
    if(n===w && args.some(literal)) all[i]=BigInt.asUintN(w,get(args[0])*get(args[1]));
  } else {
    need(n===w);
    const operand=get(args[1-j]);
    const value=op==='add'?all[i]-operand:(j===1?operand-all[i]:all[i]+operand);
    inputs[1+Number(args[j].slice(2))]=BigInt.asUintN(w,value);
  }
  return [...inputs,...cols.map(x=>all[x]),row.at(-1)];
}

export function audit(item) {
  need(shape(item,'columns,left,proof,right'));
  const {left:a,right:b,columns:c,proof:p}=item;
  need(shape(p,'cut,extra,high,low,order,split'));
  need(Array.isArray(c)&&c.every((v,i)=>Number.isInteger(v)&&v>=0&&v<a.ops.length&&(!i||v>c[i-1])));
  need(equal(a.widths,b.widths)&&a.ops.length<=80&&b.ops.length<=80);
  need(Array.isArray(p.low)&&Array.isArray(p.high)&&p.low.length===p.high.length);
  sample(a,b,c,p.low[0]); // Also checks the original, before new names appear.
  const [x,y]=transform(a,b,p.cut);
  const {w,groups}=regions(x,y,x.ops.map((_,i)=>i),p);
  const report=measure(w,groups.map(g=>g.map(r=>project(a,c,p.cut,r,w))));
  const seen=confirm(a,b,c,p,report);
  need(Array.isArray(p.extra)&&p.extra.length<=2);
  for(const t of p.extra) seen.push(sample(a,b,c,t));
  const sub=[[],[]];
  for(const t of seen) sub[t.hit].push(t.row);
  need(equal(report,measure(w,sub)));
  return report;
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {console.log(JSON.stringify(audit(JSON.parse(line))));}
    catch {console.log('REJECTED');}
  }
}
