// Compute the mass from disjoint valuation strata. Recover legal pairs
// and check the missing directions on their actual span.
import {Binary,parseNumber} from './verify_barrel.mjs';
import {compress} from './verify_diagram_set.mjs';
const need=x=>{if(!x)throw Error('invalid product reduction');};
const number=bits=>bits.reduce((a,b)=>2n*a+BigInt(b),0n);

export function simplify(ps,view,w) {
  const ns=ps[0].widths,n=ns[0],arity=ns.length,wide=arity===3;
  need(w>=4&&n>=4&&(wide?n===w&&ns[1]===w:arity===2&&n<w));
  const out=structuredClone(ps);
  let unit=0n;
  const bad=new Set(wide?['%a0','%a1']:['%a0','%t0','%t1']);
  for(const p of out) {
    const ops=p.ops,j=wide?0:1;
    const [op,width,args,flags,to]=ops[j];
    need(op==='mul'&&width===w&&!flags.length&&to===0&&args.length===2);
    if(wide){
      need(args.includes('%a0')&&args.includes('%a1'));
      ops[j]=['or',w,['0','%a0'],[],0];
    } else {
      need(JSON.stringify(ops[0])===JSON.stringify(['zext',n,['%a0'],[],w]));
      need(JSON.stringify(ops[2])===JSON.stringify(['trunc',w,['%t1'],[],n]));
      need(args.includes('%t0'));
      const c=number(parseNumber(args[1-args.indexOf('%t0')],w));
      need((c&1n)&&(!unit||c===unit));
      unit=c;
      ops[j]=['add',w,['0','%t0'],[],0];
    }
    need(!bad.has(p.ret[1])&&ops.slice(wide?1:3).every(r=>r[2].every(x=>!bad.has(x))));
  }
  const cols=new Map([[1,1n]]);
  if(view==='all'){
    if(!wide){cols.set(arity+1,1n);cols.set(arity+2,unit);}
  } else {
    view.forEach(([live,,token,ok],i)=>{
      need(!bad.has(live)&&!bad.has(ok));
      if(bad.has(token)){
        need(!wide&&live==='1'&&ok==='1');
        cols.set(arity+3+2*i,token==='%t1'?unit:1n);
      }
    });
  }
  return {out,unit,cols};
}

export function weight(m,root,xs,bits,skip,reach) {
  const w=xs[0].length;
  let sum=0n,zero=root;
  for(let t=0;t<w;t++){
    const bit=xs[0][w-1-t];
    const here=reach(m,m.and(zero,bit),bits,skip);
    sum+=BigInt(t+1)*here;
    zero=m.and(zero,m.neg(bit));
  }
  sum+=BigInt(w+2)*reach(m,zero,bits,skip);
  need(sum%2n===0n);
  return sum/2n;
}

export function actual(pool,ps,view,w,{unit,cols},classify){
  const ns=ps[0].widths,n=ns[0],top=1n<<BigInt(n-1);
  const word=x=>BigInt.asUintN(n,x);
  let inv=1n;
  if(unit)for(let b=1;b<n;b*=2)inv=word(inv*(2n-inv*unit));
  const sample=point=>{
    const xs=point.map((x,j)=>parseNumber(String(x),ns[j]));
    const {classes,data}=classify(new Binary(),ps,xs,view);
    return [classes.indexOf(1),[1n,...point,...data.map(number)]];
  };
  return pool.map((rows,id)=>{
    if(!rows.length)return [];
    let g=rows.map(row=>{
      const z=row[1];
      const args=unit?[word(inv*z),row[2]]:[1n,z,row[3]];
      const [tag,real]=sample(args);
      need(tag===id);
      row.forEach((x,i)=>{
        if(unit&&cols.has(i)){
          need(x===z&&real[i]===BigInt.asUintN(w,args[0]*cols.get(i)));
        }else if(unit||i!==1&&i!==2)need(real[i]===x);
      });
      return real;
    });
    const origin=g[0],test=[];
    if(unit){
      test.push(origin.map((v,i)=>BigInt.asUintN(w,v+2n*top*(cols.get(i)||0n))));
    } else {
      for(const j of [1,2]) test.push(origin.map((v,i)=>i===j?BigInt.asUintN(w,v+1n):v));
    }
    const complete=()=>compress(g,w).size===compress([...g,...test],w).size;
    for(const q of [1,n,n-1,2,3,n>>1,0]){
      if(complete())break;
      if(BigInt(q)>=1n<<BigInt(ns.at(-1)))continue;
      const c=BigInt(q);
      for(const z of [0n,1n,2n,3n,4n,6n,8n,12n,top-2n,top,top+4n,2n*top-1n]){
        const candidates=unit?[[z,c],[word(z*inv),c]]:[[z,1n,c],[1n,z,c],[2n,z/2n,c]];
        for(const p of candidates){
          const [tag,val]=sample(p);
          if(tag===id)g.push(val);
        }
      }
      g=compress(g,w).chosen.map(i=>g[i]);
    }
    need(complete());
    return g;
  });
}
