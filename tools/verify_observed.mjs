#!/usr/bin/env node
// Project full guarded trace generators to selected operation results.
import {createInterface} from 'node:readline';
import {audit} from './verify_transfer.mjs';
import {shape} from './verify_barrel.mjs';

for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})) {
  try {
    const q=JSON.parse(line);
    if(!shape(q,'columns,left,proof,right') || !Array.isArray(q.columns))
      throw Error('missing observations');
    console.log(JSON.stringify(audit(q.left,q.right,q.proof,q.columns)));
  } catch { console.log('REJECTED'); }
}
