// node >= 24. Execute the pinned packer body without installing its Solana client.
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import { execFileSync } from 'node:child_process';
import { stripTypeScriptTypes } from 'node:module';
const [cli, lean] = process.argv.slice(2);
if (!cli || !lean) throw Error('Usage: node abi.mjs CLI_CHECKOUT LEAN_CHECKOUT');
function source(dir, rev, file) {
  return execFileSync('git', ['-C', dir, 'show', rev + ':' + file], {encoding:'utf8',maxBuffer:8e6});
}
const cliRef = '08e3422f3997997aa226cfdd92c923bdacc3b39f';
const leanRef = '887ba025a0f3c5429dba128756ff2f5364449c03';
const instructions = source(cli, cliRef, 'src/lean/instructions.ts');
const constants = source(cli, cliRef, 'src/lean/constants.ts');
const config = JSON.parse(source(cli, cliRef, 'lean-mainnet-r4.json')).fundingCfg;
const body = instructions.match(/^export function packFundingCfg\([\s\S]*?^}/m)[0];
const limits = [...constants.matchAll(/^export const MAX_FUND_(?:8H_BPS|DEADBAND_E6) = [\d_]+n;/gm)].map(m=>m[0]);
assert.equal(limits.length, 2);
const code = stripTypeScriptTypes([...limits,body].join('\n'));
const {packFundingCfg} = await import('data:text/javascript,'+encodeURIComponent(code));
const program = source(lean, leanRef, 'Percolator/Program.lean');
const decoder = program.slice(program.indexOf('def computeBuiltInFunding'));
assert.match(decoder, /let baseIntE6\s*:= fundingCfg &&& 0xFFFF/);
for (const [name,shift] of [['deadbandE6',16],['maxFundE6',32],['decaySlots',48]]) {
  const line = decoder.split('\n').find(l=>l.includes('let '+name));
  assert.ok(line?.includes('(fundingCfg >>> '+shift+') &&& 0xFFFF'),name);
}
// Translate this one pinned return expression and the four decoder lanes.
// Fail closed if either side stops matching the supported source syntax.
if (process.argv[4]) {
  const match = body.match(/return base \| \(db << (\d+)n\) \| \(cap << (\d+)n\) \| \(dec << (\d+)n\);/);
  assert.ok(match);
  const names = ['base','db','cap','dec'];
  const shifts = [0,...match.slice(1).map(Number)];
  const parts = ['(set-logic QF_BV)',...names.map(n=>'(declare-const '+n+' (_ BitVec 16))')];
  const lanes = names.map((n,i)=>'(bvshl ((_ zero_extend 48) '+n+') (_ bv'+shifts[i]+' 64))');
  parts.push('(define-fun word () (_ BitVec 64) '+lanes.reduce((a,b)=>'(bvor '+a+' '+b+')')+')');
  // These offsets and masks are guarded against the Lean source above.
  const equations = names.map((n,i)=>'(= ((_ extract '+(16*i+15)+' '+16*i+') word) '+n+')');
  parts.push('(assert (not (and '+equations.join(' ')+')))','(check-sat)');
  writeFileSync(process.argv[4],parts.join('\n')+'\n');
}
const fields = ['baseIntE6','deadbandE6','maxFund8hBps','decaySlots'];
let count=0;
function check(values) {
  const word = packFundingCfg(Object.fromEntries(fields.map((k,i)=>[k,values[i]])));
  const bytes = Buffer.alloc(8);
  bytes.writeBigUInt64LE(word);
  assert.deepEqual(fields.map((_,i)=>bytes.readUInt16LE(2*i)),values);
  count++;
  return word;
}
assert.equal(check(fields.map(k=>config[k])).toString(),config.packed);
for(const cap of [1,2,99,100,999,1000])
 for(const base of [0,1,Math.min(65535,cap*100)])
  for(const band of [0,1,255,256,49999,50000])
   for(const decay of [1,255,256,32768,65535]) check([base,band,cap,decay]);
const invalid=[[101,0,1,1],[0,50001,1,1],[0,0,0,1],[0,0,1001,1],[0,0,1,0],[0,0,1,65536],[-1,0,1,1],[0.5,0,1,1]];
for(const v of invalid) assert.throws(()=>check(v), RangeError);
console.log(JSON.stringify({cliRef,leanRef,validCalls:count,rejected:invalid.length,manifestWord:config.packed}));
