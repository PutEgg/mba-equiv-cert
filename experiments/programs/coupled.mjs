// Exact attainability on original programs. The universal bounds are
// separate proof obligations and are never inferred from these points.
import {createInterface} from 'node:readline';
import {Binary,parseNumber,shape,compute} from '../../tools/verify_barrel.mjs';
import {project} from '../../tools/verify_cofactors.mjs';
import {compress} from '../../tools/verify_diagram_set.mjs';

function need(b){if(!b)throw Error("invalid sample");}
const asInt=bits=>bits.reduce((s,b)=>2n*s+BigInt(b),0n);

function inspect(m) {
  need(shape(m,'add,h,left,low,right,t,view'));
  const {left:a,right:b,low,add,t,h,view}=m;
  need(String(a.widths)===String(b.widths));
  const w=Math.max(...a.widths,...a.ops.concat(b.ops).flatMap(o=>[o[1],o[4]]));
  need(Number.isInteger(h)&&Number.isInteger(t)&&0<=h&&h<=t&&t<=w&&w<=64);
  need(Array.isArray(low)&&low.length&&Array.isArray(add));
  need(add.length===Number(h<w)+Number(t<w));
  const points=low.concat(add);
  need(points.length===new Set(points.map(p=>p.join('/'))).size);
  const diff=[];
  const rows=points.map((pt,i)=>{
    need(Array.isArray(pt)&&pt.length===a.widths.length);
    const xs=pt.map((s,i)=>parseNumber(s,a.widths[i]));
    const d=new Binary();
    const {live,ret,data}=project(d,a,xs,view);
    const [y,g,f]=compute(d,b,xs);
    need(live===1&&g===1&&f===1&&y.length===ret.length);
    const change=asInt(y)-asInt(ret);
    need((change!==0n)===(i>=low.length));
    if(change)diff.push(change);
    return [1n,...xs.map(asInt),...data.map(asInt),change?1n:0n,asInt(y)];
  });
  function check(z,v) {
    const m=1n<<BigInt(v);
    need(z%m===0n&&z%(m*2n)!==0n);
  }
  if(diff.length)check(diff[0],h);
  if(diff.length>1)check(diff[1]-diff[0],t);
  function size(data) {
    const n=compress(data,w).size;
    return [n-compress(data.map(r=>r.map(x=>x+x)),w).size,n];
  }
  const [k,log]=size(rows.slice(0,low.length).map(r=>r.slice(0,-2)));
  const [joint,joint_log]=size(rows);
  const [returned,word_log]=size(rows.map(r=>r.slice(0,-2).concat(r.at(-1))));
  const [bit,bit_log]=size(rows.map(r=>r.slice(0,-1)));
  need(k===low.length&&joint===points.length&&bit===k+Number(h<w)&&returned===bit);
  need(word_log===log+w-h&&bit_log===log+Number(h<w)*w&&joint_log===bit_log+w-t);
  return {w,k,log,returned,bit,joint,word_log,bit_log,joint_log};
}
for await(const s of createInterface({input:process.stdin,crlfDelay:Infinity})) {
  try {console.log(JSON.stringify(inspect(JSON.parse(s))));}
  catch {console.log('REJECTED');}
}
