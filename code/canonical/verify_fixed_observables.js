"use strict";
// Gaussian-period specialization with q=3 and p=2393. Uses proof coordinates.
const p=2393,q=3,n=p*p-1,s=n/9;
let count=0;
function eq(ok){++count;if(!ok)throw new Error("failed check "+count);}
const pack=(a,b)=>a+p*b;
function add(x,y){return pack((x%p+y%p)%p,(Math.floor(x/p)+Math.floor(y/p))%p);}
function mul(x,y){const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);
  return pack((a*c+3*b*d)%p,(a*d+b*c)%p);}
function pow(x,k){let r=1;while(k){if(k%2)r=mul(r,x);x=mul(x,x);k=Math.floor(k/2);}return r;}
for(let k=2;k*k<=p;k++)eq(p%k!==0);
eq(pow(3,(p-1)/2)===p-1);eq(p%3===2 && n%9===0 && n%27!==0);
const x=pack(1849,407),z=pow(x,q),w0=mul(q,x);
eq(pow(x,9)===1 && pow(x,3)!==1);eq(z===pack(1196,711));
const roots=[];
for(let i=0;i<q;i++){
  const y=mul(x,pow(z,i));
  roots.push(add(y,pow(y,n-1)));
}
eq(JSON.stringify(roots)==="[1305,1881,1600]");
for(let i=0;i<q;i++){
  const r=roots[i];
  eq(r<p);eq((r*r%p*r-3*r+1)%p===0);
  eq(((2-r-r*r)%p+p)%p===roots[(i+1)%q]);
}
const leading=pow(pow(w0,q),s);
eq(leading!==1 && pow(leading,q)===1);
let ratios=[];
for(let m=1;m<=7;m++){
  const w=roots.reduce((a,r,i)=>add(a,mul(pow(r,m),pow(z,(q-i)%q))),0);
  const h=mul(w,pow(w0,n-1));
  eq(w!==0 && pow(h,n/q)===1);
  eq(pow(pow(w,q),s)===leading);
  ratios.push([h%p,Math.floor(h/p)]);
}
console.log(JSON.stringify({assertions:count,p,roots,ratios}));
