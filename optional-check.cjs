'use strict';
// Optional computational checks only. Run: node optional-check.cjs
const assert=require('node:assert/strict');

function go(n,k,maxE,cut) {
 const pc=Array.from({length:1<<n},(_,s)=>s.toString(2).replaceAll('0','').length);
 const masks=Array.from({length:n+1},(_,d)=>pc.map((q,m)=>q===d?m:0).filter(Boolean));
 const ALL=(1<<n)-1, counts={}, rows=[];
 let tested=0, failed=false, sat=null;
 function path(A,x,goal,len,seen){
  if(len===1)return (A[x]&(1<<goal))!==0;
  for(let b=A[x]&~(seen|1<<goal);b;b&=b-1){
   const i=31-Math.clz32(b&-b);
   if(path(A,i,goal,len-1,seen|1<<i))return true;
  }
  return false;
 }
 function check(e){
  if(++tested>cut){failed=true;return true;}
  const A=rows.map(r=>r<<n).concat(new Array(n).fill(0));
  for(let i=0;i<n;++i)for(let j=0;j<n;++j)if(rows[i]>>j&1)A[j+n]|=1<<i;
  let reach=1,work=1;
  while(work){const v=31-Math.clz32(work&-work);work&=work-1;const add=A[v]&~reach;reach|=add;work|=add;}
  if(reach!==(1<<(2*n))-1)return false;
  (counts[e]??={checkedConnected:0,free:0}).checkedConnected++;
  for(let i=0;i<n;++i)for(let j=0;j<n;++j)if((rows[i]>>j&1)&&path(A,i,j+n,k-1,1<<i))return false;
  counts[e].free++;
  for(let i=0;i<n;++i)for(let j=0;j<n;++j)if(!(rows[i]>>j&1)&&!path(A,i,j+n,k-1,1<<i))return false;
  sat={e,rows:rows.slice()};return true;
 }
 function gen(e,used,prevD,prevM,t){
  if(rows.length===n)return e===t&&used===ALL&&check(t);
  const rem=n-rows.length;
  for(let d=prevD;d<=n&&e+rem*d<=t;d++){
   if(e+d+(rem-1)*n<t)continue;
   for(const m of (rows.length===0?[(1<<d)-1]:masks[d])){
    if(d===prevD&&m<prevM)continue;
    if(e+d+pc[ALL&~(m|used)]>t)continue;
    rows.push(m);if(gen(e+d,used|m,d,m,t))return true;rows.pop();
   }
  }
  return false;
 }
 for(let t=2*n-1;t<=maxE;++t)if(gen(0,0,1,1,t))break;
 return {tested,counts,failed,sat};
}

function verifyC10(){
 const R=[[0,4,6],[2,4],[0,3,6],[0,5,6],[0,1,6],[5],[0,1,3,4,5,6]];
 const A=[...R.map(a=>a.map(x=>7+x)),...Array.from({length:7},(_,i)=>R.flatMap((r,j)=>r.includes(i)?[j]:[]))];
 const C=Array.from({length:7},()=>Array(7).fill(0));
 function dfs(p){if(p.length===10){C[p[0]][p[9]-7]++;return;}for(const y of A[p.at(-1)])if(!p.includes(y))dfs([...p,y]);}
 for(let x=0;x<7;++x)dfs([x]);
 for(let x=0;x<7;++x)for(let y=0;y<7;++y)assert.equal(C[x][y]===0,R[x].includes(y));
 assert.equal(R.reduce((a,r)=>a+r.length,0),21);
 assert.equal(C.flat().reduce((a,b)=>a+b,0),386);
 assert.deepEqual(A[5],[12]);assert.deepEqual(A[9],[1]);
 console.log(JSON.stringify({c10:C}));
}

verifyC10();
const result=go(6,8,14,20e6);
assert.equal(result.failed,false);assert.equal(result.sat,null);assert.equal(result.tested,1793474);
console.log(JSON.stringify(result));
