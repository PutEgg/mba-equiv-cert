#!/usr/bin/env node
// Count by the subtype of source word and the residue of the result.
// The computation uses BigInt for both values and counts.
import {createInterface} from 'node:readline';
import {pathToFileURL} from 'node:url';
import {Binary,compute,shape} from './verify_barrel.mjs';

function need(x) {if (!x) throw Error("unsupported shift count");}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const power=i=>1n<<BigInt(i);
const lit=v=>/^[0-9]+$/.test(v);

// Remove complete periods. Transpose the remaining staircase using
// the one-past endpoint instead of the last included point.
function floors(n,m,a,b) {
  let answer=0n;
  while (true) {
    answer+=(a/m)*(n*(n-1n)/2n)+(b/m)*n;
    a%=m; b%=m;
    const end=a*n+b;
    if(end<m) return answer;
    [n,b,m,a]=[end/m,end%m,a,m];
  }
}

export function window(w,c,k,b,r,d) {
  need(w>=1&&w<=64&&c>=0&&c<w&&r>=0&&d>=1&&r+d<=w);
  need(k>=0n&&k<power(w)&&b>=0n&&b<power(w));
  const shift=power(w-c);
  const n=shift/2n, m=power(r), size=m*power(d);
  // Subtract this amount from the unsliced result for sign-bit-one inputs.
  const diff=(k*shift)%size;
  if(diff===0n) return 0n;
  const start=k*n+b;
  const under=cut=>n+floors(n,m,k,start)-floors(n,m,k,start+m-cut);
  let count=n;
  if(diff<=m) count=under(diff);
  else if (diff>=size-m) count=n-under(diff+m-size);
  need(count>=0n&&count<=n);
  return count*power(c);
}

export function analyze(a,b) {
  const ns=a.widths;
  need(Array.isArray(ns)&&ns.length>=1&&ns.length<=12);
  need(ns.every(n=>Number.isInteger(n)&&n>0&&n<=64));
  need(eq(ns,b.widths)&&eq(a.ret,b.ret)&&a.ops.length===b.ops.length);
  for(const v of [a,b]) {
    need(shape(v,'ops,ret,widths'));
    compute(new Binary(),v,ns.map(n=>Array(n).fill(0)));
  }
  const ops=a.ops;
  const idx=ops.findIndex((z,i)=>!eq(z,b.ops[i]));
  need(idx>=0&&idx<ops.length-1);
  const [name,w,[x,count]]=ops[idx];
  need(name==='lshr'&&w>1&&eq(b.ops[idx],['ashr',...ops[idx].slice(1)]));
  for(const [i,[op,n,args,flags]] of ops.entries()) {
    need(flags.length===0 && (i===idx || eq(ops[i],b.ops[i])));
    if(i!==idx&&i!==ops.length-1&&['lshr','ashr','shl'].includes(op))
      need(lit(args[1])&&BigInt(args[1])<BigInt(n));
  }
  const root=t=>t.startsWith('%t')?ops[Number(t.slice(2))]:[];
  function arg(t) {
    need(t.startsWith('%a'));
    return Number(t.slice(2));
  }
  const last=ops.at(-1);
  need(last[0]==='lshr'&&last[1]===1&&last[2][0]==='0');
  const [inv,,[flag,one]]=root(last[2][1]);
  need(inv==='xor'&&one==='1');
  const [test,,[amount,max]]=root(flag);
  need(test==='cmp_ult'&&max===String(w));
  need(eq(root(count),['select',w,[flag,amount,'0'],[],0]));
  // Propagate all w candidate counts backwards at once.
  let cur=amount, valid=Array.from({length:w},(_,i)=>[i,BigInt(i)]);
  while(cur.startsWith('%t')) {
    const [op,n,args]=root(cur);
    if(op==='zext') {
      cur=args[0];valid=valid.filter(([,v])=>v<power(n));
      continue;
    }
    need(op==='add'||op==='sub');
    const variable=Number(lit(args[0]));
    cur=args[variable];
    const k=BigInt(args[1-variable]);
    valid=valid.map(([i,v])=>[i,BigInt.asUintN(n,op==='add'?v-k:variable?k-v:v+k)]);
  }
  const j=arg(cur);
  need(valid.length>0&&new Set(valid.map(t=>t[1])).size===valid.length);
  const bits=ns.reduce((m,n)=>m+n);
  const copies=power(bits-ns[j]);
  const live=copies*BigInt(valid.length);
  let rule,values;
  function times(args) {
    const j=Number(lit(args[0]));
    return [args[j],BigInt(args[1-j])];
  }
  if(lit(x)&&BigInt(x)<power(w-1)) {
    rule='clear';
    values=valid.map(()=>0n);
  } else {
    let [d,t]=a.ret;
    if(root(t)[0]==='trunc') {
      need(root(t)[1]===w);
      t=root(t)[2][0];
    } else need(d===w);
    const shifted='%t'+idx;
    if(t===shifted) {
      rule='sign';
      let signed;
      if(root(x)[0]==='mul'&&root(x)[2].every(z=>!lit(z))) {
        const factors=root(x)[2];
        const and=factors.find(v=>root(v)[0]==='and');
        need(and);
        const uses=[...root(and)[2],factors[1-factors.indexOf(and)]].map(arg);
        need(new Set([...uses,j]).size===4);
        // Compute pairs that avoid a shared one bit by the recurrence.
        let avoid=1n;
        for(let i=0;i<w;i++) avoid*=3n;
        signed=(power(w*2)-avoid)*power(w-1)*power(bits-ns[j]-3*w);
      } else {
        let val=x, factor=1n;
        if(root(val)[0]==='mul') [val,factor]=times(root(val)[2]);
        if(root(val)[0]==='shl') {
          const [base,s]=root(val)[2];
          factor<<=BigInt(s);val=base;
        }
        need(arg(val)!==j);
        signed=BigInt.asUintN(w,factor)===0n?0n:copies/2n;
      }
      values=valid.map(([i])=>i>w-d?signed:0n);
    } else {
      rule='slice';
      need(arg(x)!==j);
      let r=0;
      while(root(t)[0]==='lshr') {
        const [,n,[u,v]]=root(t);
        need(n===w&&lit(v));
        r+=Number(v);t=u;
      }
      need(r<w);
      let mul=1n,bias=0n;
      if(root(t)[0]==='add') [t,bias]=times(root(t)[2]);
      if(root(t)[0]==='mul') [t,mul]=times(root(t)[2]);
      need(t===shifted);
      values=valid.map(([i])=>window(w,i,mul,bias,r,Math.min(w-r,d))*power(bits-ns[j]-w));
    }
  }
  need(values.every(n=>n>=0n&&n<=copies));
  const different=String(values.reduce((x,y)=>x+y));
  return {rule,bits,width:w,counts:valid.map(t=>t[0]),by_count:values.map(String),
          live:String(live),target:String(live),lost:'0',gain:'0',different};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
    try {
      const z=JSON.parse(line);
      need(shape(z,'left,right'));
      console.log(JSON.stringify(analyze(z.left,z.right)));
    } catch {console.log('REJECTED');}
  }
}
