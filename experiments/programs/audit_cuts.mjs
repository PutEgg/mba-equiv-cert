// The driver supplies well-typed test instances and direct truth-table results.
import {createInterface} from 'node:readline';
import {local} from '../../tools/trace_cut.mjs';
import {algebra} from '../../tools/verify_trace.mjs';

let total=0;
for await (const text of createInterface({input:process.stdin,crlfDelay:Infinity})) {
  const [w,p,tests]=JSON.parse(text);
  for (const [kind,col,plan,expected] of tests) {
    const cols=col?[col.map(BigInt)]:[];
    const ans={nodes:0,calls:0,terms:0};
    let good=true;
    try {
      local(p,1,{cuts:[plan]},w,kind==='base'?cols:[],kind==='extension'?cols:[],
            kind==='safe'?null:{normals:kind==='pass'?cols:[]},
            {normals:kind==='fail'?cols:[]},algebra,ans);
    } catch { good=false; }
    if (expected!==good) throw new Error(JSON.stringify({w,p,kind,col,plan,expected}));
    total++;
  }
}
console.log(total);
