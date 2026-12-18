"use strict";

// Exact arithmetic controls for the adaptive semiprime proof.
// Run with node verify_adaptive_small_field.js.
function check(ok, message) { if (!ok) throw new Error(message); }
function prime(n) {
  for (let d=2; d*d<=n; d++) if (n%d===0) return false;
  return n>=2;
}
function mod(x,q) { return ((x%q)+q)%q; }
function inv(x,q) {
  for (let b=1; b<q; b++) if (b*x%q===1) return b;
  throw new Error("Nonunit");
}
function rank(rows,q) {
  if (!rows.length) return 0;
  const a=rows.map(row=>row.slice());
  let r=0;
  for (let j=0; j<a[0].length && r<a.length; j++) {
    const k=a.findIndex((row,i)=>i>=r && row[j]!==0);
    if(k<0) continue;
    [a[k],a[r]]=[a[r],a[k]];
    const s=inv(a[r][j],q);
    a[r]=a[r].map(x=>mod(x*s,q));
    for(let i=0; i<a.length; i++) if(i!==r && a[i][j]){
      const factor=a[i][j];
      a[i]=a[i].map((x,z)=>mod(x-factor*a[r][z],q));
    }
    r++;
  }
  return r;
}
function mulSeries(a,b,q) {
  const c=Array(a.length).fill(0);
  for(let i=0;i<a.length;i++) for(let j=0;j+i<c.length;j++)
    c[i+j]=mod(c[i+j]+a[i]*b[j],q);
  return c;
}
function order(a,q) {
  let z=1;
  for(let e=1;e<q;e++){ z=z*a%q; if(z===1) return e; }
  throw new Error("No multiplicative order");
}
let invariantCases=0, scheduleCases=0;
for(let q=3;q<=31;q+=2) if(prime(q)){
  for(let a=1;a<q;a++){
    const e=order(a,q), h=(q-1)/e;
    const one=Array(q-1).fill(0); one[0]=1;
    const base=one.slice(); base[1]=q-1;
    let unit=one;
    for(let k=0;k<a;k++) unit=mulSeries(unit,base,q);
    const tauLambda=unit.map((x,j)=>mod(one[j]-x,q));
    let power=one;
    const powers=[];
    for(let j=0;j<q-1;j++){
      powers.push(power.map((x,k)=>mod(x-(k===j?1:0),q)));
      power=mulSeries(power,tauLambda,q);
    }
    // Dimensions of fixed spaces at each filtration prove, in this
    // truncated toy model, exactly which leading lambda order occurs.
    let deeper=0;
    for(let j=q-2;j>=0;j--){
      const dim=q-1-j-rank(powers.slice(j),q);
      check(dim-deeper===(j%e===0?1:0),"Unexpected fixed-filtration jump");
      deeper=dim; invariantCases++;
    }
    const transitionFields=Array.from({length:q-1},(_,i)=>i===q-2?q*e:e);
    check(transitionFields.reduce((x,y)=>x+y,0)===(q-2)*e+q*e,"Weight error");
    check(transitionFields.reduce((x,y)=>x+y,0)<2*q*q,"Weight bound");
    const critical=Array.from({length:q-2},(_,i)=>i+1).filter(t=>t%e===0);
    check(critical.length===h-1,"Off-by-one in early critical indices");
    const old=e*(q-e+1)*(q-1);
    check(old*h<=q**3,"Coindex field bound");
    scheduleCases++;
  }
}
function multiply(a,b,q) {
  return a.map(row=>b[0].map((_,j)=>mod(row.reduce((s,x,k)=>s+x*b[k][j],0),q)));
}
function balanced(block,q){
  const n=block.length+1, a=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n-1;i++) for(let j=0;j<n-1;j++){
    const x=block[i][j]; a[i][j]=x;
    a[i][n-1]=mod(a[i][n-1]-x,q);
    a[n-1][j]=mod(a[n-1][j]-x,q);
    a[n-1][n-1]=mod(a[n-1][n-1]+x,q);
  }
  return a;
}
let matrixCases=0, noTrace=0;
function testMatrix(a,q) {
  const n=a.length;
  let pow=a, allZero=true;
  for(let k=1;k<=n;k++){
    const tr=mod(pow.reduce((s,row,i)=>s+row[i],0),q);
    if(tr){
      check(new Set(pow.map((row,i)=>row[i])).size>1,"Nonzero trace, constant diagonal");
      allZero=false;
    }
    if(k<n) pow=multiply(pow,a,q);
  }
  // Stabilized rank computes the generalized zero eigenspace, without
  // dividing by any Newton integer or diagonalizing the input.
  const ambientZero=n-rank(pow,q);
  check(ambientZero>=2,"Missing flag contributions");
  if(allZero) {
    check((ambientZero-2)%q===q-2,"Wrong quotient zero multiplicity");
    noTrace++;
  }
  matrixCases++;
}
for(let code=0;code<81;code++){
  let t=code;const v=[];
  for(let j=0;j<4;j++){v.push(t%3);t=Math.floor(t/3);}
  testMatrix(balanced([v.slice(0,2),v.slice(2)],3),3);
}
let state=2;
function next(q){state=(state*16807)%2147483647;return state%q;}
for(const [q,n] of [[3,15],[5,15],[7,21]]){
  for(let j=0;j<36;j++){
    const block=Array.from({length:n-1},()=>Array.from({length:n-1},()=>next(q)));
    testMatrix(balanced(block,q),q);
  }
}
check(3*705*2+13*356===4429*2,"Two-prime norm exponent");
check(356*(15*712-210)*94===349*705*2*712,"Larger coindex identity");
check((15*94-14)*94===349*4*94,"Smaller coindex identity");
console.log("Adaptive small-field controls "+JSON.stringify({invariantCases,scheduleCases,matrixCases,noTrace}));

function verifyTransposeLift() {
  let total=0, flat=0, extractions=0;
  const p=3, n=3;
  const mod=x=>(x%p+p)%p;
  for(let code=0;code<p**(n*(n-1));code++){
    let state=code;
    const A=Array.from({length:n},()=>Array(n).fill(0));
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      if(i!==j){A[i][j]=state%p;state=Math.floor(state/p);}
    }
    for(const sign of [-1,1]){
      total++;
      const D=A.map((row,i)=>row.map((v,j)=>mod(v-sign*A[j][i])));
      const annihilates=D.every((row,i)=>row.every((v,j)=>mod(v-D[i][0]-D[0][j]+D[0][0])===0));
      if(!annihilates)continue;
      flat++;
      const a=D.map(row=>row[0]);
      const zero=D.every(row=>row.every(v=>v===0));
      if(!D.every((row,i)=>row.every((v,j)=>v===mod(a[i]-a[j]))))throw Error("difference gauge");
      if(sign===-1&&!zero)throw Error("skew correction");
      if(!zero){
        extractions++;
        const size=a.filter(v=>v===a[0]).length;
        if(size===0||size===n)throw Error("missing proper phase level set");
      }
    }
  }
  return {total,flat,extractions};
}
console.log(JSON.stringify(verifyTransposeLift()));
