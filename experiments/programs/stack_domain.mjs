// Independent check of the entire interval and both returns. Two splits
// on the most significant input bit. No formula from the Python run.
import {readFileSync} from 'node:fs';
import {Binary,compute,parseNumber} from '../../tools/verify_barrel.mjs';

const {left:a,right:b,hole}=JSON.parse(readFileSync(0,"utf8"));
function need(v){if(!v)throw Error("unexpected stack domain");}
need(typeof hole==="boolean"&&a.widths.length===1&&b.widths.length===1&&a.widths[0]===32&&b.widths[0]===32);
let nodes=0,live=0,gain=0;
for(const sign of [0,1]) {
  const d=new Binary();
  const x=Array.from({length:32},(_,i)=>i===0?sign:d.branch(i,0,1));
  const [u,s,g]=compute(d,a,[x],null,512);
  const [v,t,h]=compute(d,b,[x]);
  const valid=d.and(s,g);
  const atLeast128=d.neg(d.less(x,parseNumber('128',32)));
  const fewer256=d.less(x,parseNumber('256',32));
  const gained=hole?d.and(atLeast128,fewer256):0;
  need(valid===d.neg(gained)&&d.and(t,h)===1&&u.length===v.length);
  need(u.every((z,i)=>d.and(d.xor(z,v[i]),valid)===0));
  function ways(k,i) {
    if(k<2) return k*2**(32-i);
    const j=d.vars[k];
    return 2**(j-i)*(ways(d.low[k],j+1)+ways(d.high[k],j+1));
  }
  live+=ways(valid,1);
  gain+=ways(gained,1);
  nodes=Math.max(nodes,d.vars.length);
}
console.log(JSON.stringify({nodes,counts:{live,gain,target:2**32,lost:0,different:0}}));
