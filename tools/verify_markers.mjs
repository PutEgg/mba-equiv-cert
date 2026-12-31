#!/usr/bin/env node
// Reconstruct the augmented trace from each gate and the four programs.
// Check the rank loss in the augmented quotient when each class is absent.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,parseNumber,shape} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';
import {audit,classify} from './verify_profile.mjs';

const need=b=>{if(!b)throw Error("invalid monitoring certificate");};
const num=v=>v.reduce((x,y)=>2n*x+BigInt(y),0n);
function evaluate(profile,pt){
  const ns=profile.programs[0].widths;
  need(Array.isArray(pt)&&pt.length===ns.length);
  const xs=pt.map((v,k)=>parseNumber(v,ns[k]));
  const ans=classify(new Binary(),profile.programs,xs,profile.view);
  need(ans.classes.filter(t=>t===1).length===1);
  return [ans.classes.indexOf(1),[1n,...xs.map(num),...ans.data.map(num)]];
}

function recover(profile,bag,w){
  const [kind,i,op]=profile.proof.transform;
  const p=profile.programs[0],n=p.widths.length;
  let scale=1n;
  if(kind==='unit'){
    // Private input times an odd multiplier. Compare the observed full
    // row of its preimage after pushing that row forward by the unit.
    scale=BigInt(p.ops[op][2].find(a=>!a.startsWith('%')));
  }
  let inv=1n;
  for(let j=1;j<w;j*=2)inv=BigInt.asUintN(w,inv*(2n-inv*scale));
  need(BigInt.asUintN(w,inv*scale)===1n);
  return bag.map((g,classId)=>g.map(row=>{
    const args=row.slice(1,n+1);
    const affected=new Set();
    if(kind==='unit'){
      args[i]=BigInt.asUintN(w,args[i]*inv);
      affected.add(1+i);
      if(profile.view==='all'){
        if(op)affected.add(n+1);
      }else profile.view.forEach((t,j)=>{
        if(t[2]==='%a'+i||(op&&t[2]==='%t0'))affected.add(n+3+2*j);
      });
    }
    const [c,v]=evaluate(profile,args.map(String));
    need(c===classId&&v.length===row.length);
    need(v.every((x,j)=>BigInt.asUintN(w,x*(affected.has(j)?scale:1n))===row[j]));
    return v;
  }));
}

function check(profile,bag,r,extra) {
  const {k,w,universal:cost}=r;
  need(shape(extra,'gates,points')&&Array.isArray(extra.gates)&&extra.gates.length===cost);
  const flags=extra.gates.map(g=>{
    need(shape(g,'group,weights')&&Number.isInteger(g.group)&&bag[g.group]?.length);
    need(Array.isArray(g.weights)&&g.weights.length===bag[g.group][0].length);
    g.weights.forEach(v=>parseNumber(v,w));
    return [g.group,g.weights.map(BigInt)];
  });
  need(new Set(flags.map(t=>t[0])).size===cost);
  function extend(id,row){
    return row.concat(flags.map(([c,coef])=>{
      if(c!==id)return 0n;
      const v=BigInt.asUintN(w,coef.reduce((s,a,i)=>s+a*row[i],0n));
      need(v===0n||v===(1n<<BigInt(w-1)));
      return v;
    }));
  }
  const blocks=bag.map((g,id)=>g.map(v=>extend(id,v)));
  const volume=compress(blocks.flat(),w).size;
  const twice=v=>v.map(x=>x*2n);
  const small=compress(blocks.flat().map(twice),w).size;
  need(volume===r.volume+cost&&volume-small===k+cost);
  const active=blocks.filter(g=>g.length);
  for(const g of active) {
    const sub=blocks.flatMap(v=>v===g?v.map(twice):v);
    need(compress(sub,w).size-small<k+cost);
  }
  need(Array.isArray(extra.points)&&extra.points.length===k+cost);
  const rows=extra.points.map(t=>extend(...evaluate(profile,t)));
  need(compress(rows,w).size===volume);
  return {size:k+cost,volume,groups:active.length,k,cost};
}

export function certify(msg,details=false){
  need(shape(msg,'extension,profile'));
  const {profile,extension}=msg;
  let ans;
  const report=audit(profile,(pool,r)=>{
    const bag=recover(profile,pool,r.w);
    ans=check(profile,bag,r,extension);
    const {points,gates}=extension;
    const altered=gates.length?gates.map((t,i)=>i?t:{...t,weights:t.weights.map(()=>'0')}):[{}];
    let refused=0;
    for(const bad of [{points:points.slice(0,-1),gates},{points,gates:altered}]) {
      try{check(profile,bag,r,bad);}
      catch{refused++;}
    }
    need(refused===2);
    ans.refused=refused;
  });
  return details?{marker:ans,...report}:ans;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try{console.log(JSON.stringify(certify(JSON.parse(line),process.argv[2]==="--details")));}
    catch{console.log("REJECTED");}
  }
