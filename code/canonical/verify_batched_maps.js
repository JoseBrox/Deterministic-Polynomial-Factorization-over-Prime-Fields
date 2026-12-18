// Exact finite reference, ordinary Euclidean gcd and proof-coordinate test fixtures; not a production benchmark.
function verify(){
 const count={checks:0,maps:0,periods:0,lowerCuts:0,gcdQueries:0,coordinatePeriods:0,pushforwards:0,groupoids:0,facePatterns:0,chargeEvents:0,halvings:0,ledger:0};
 const ok=(b,msg)=>{if(!b)throw Error(msg);count.checks++},p=1009,mod=x=>(x%p+p)%p;
 const pow=(a,n)=>{let r=1;a=mod(a);while(n){if(n%2)r=r*a%p;n=Math.floor(n/2);if(n)a=a*a%p}return r},iv=x=>{if(!mod(x))throw Error("inverse of zero");return pow(x,p-2)};
 const norm=a=>{a=a.map(mod);while(a.length&&!a[a.length-1])a.pop();return a},add=(a,b)=>norm(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0))),sc=(a,t)=>norm(a.map(x=>mod(x*t)));
 function mul(a,b){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return norm(c)}
 function div(a,b){a=norm(a);b=norm(b);if(!b.length)throw Error("div0");let v=Array(Math.max(0,a.length-b.length+1)).fill(0),ib=iv(b[b.length-1]);while(a.length>=b.length){let i=a.length-b.length,t=mod(a[a.length-1]*ib);v[i]=t;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-t*b[j]);a=norm(a)}return [norm(v),a]}
 const gcd=(a,b)=>{while(b.length){let r=div(a,b)[1];a=b;b=r}return sc(a,iv(a[a.length-1]))},prod=rs=>rs.reduce((a,t)=>mul(a,[-t,1]),[1]),ev=(a,t)=>a.reduceRight((s,c)=>mod(s*t+c),0),eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function algebra(roots){let F=prod(roots),rr=a=>div(a,F)[1],rm=(a,b)=>rr(mul(a,b));
  const lc=roots.map(t=>{let [a,b]=div(F,[-t,1]);ok(!b.length,"linear divisor");return sc(a,iv(ev(a,t)))});
  const interp=ys=>ys.reduce((a,t,i)=>add(a,sc(lc[i],t)),[]),compose=(a,b)=>{let c=[];for(let j=a.length-1;j>=0;j--)c=add(rm(c,b),[a[j]]);return c};
  function inv(a){let g=gcd(F,a);if(g.length>1){if(g.length===F.length)throw Error("zero pivot");throw {cut:g};}let A=F,B=rr(a),x=[],y=[1];while(B.length){let [q,r]=div(A,B);[A,B]=[B,r];[x,y]=[y,add(x,sc(mul(q,y),-1))]}return rr(sc(x,iv(A[0])))}
  function test(a){a=rr(a);if(!a.length)return false;inv(a);return true;}
  const ynorm=A=>{A=A.map(rr);while(A.length&&!A[A.length-1].length)A.pop();return A};
  function yprod(vals){let A=[[1]];for(let a of vals){let B=Array.from({length:A.length+1},()=>[]);for(let i=0;i<A.length;i++){B[i]=add(B[i],sc(rm(A[i],a),-1));B[i+1]=add(B[i+1],A[i])}A=B}return A}
  function ydiv(A,B){A=ynorm(A);B=ynorm(B);if(!B.length)throw Error("ydiv0");let C=Array.from({length:Math.max(0,A.length-B.length+1)},()=>[]),ib=inv(B[B.length-1]);while(A.length>=B.length){let i=A.length-B.length,t=rm(A[A.length-1],ib);C[i]=t;for(let j=0;j<B.length;j++)A[i+j]=add(A[i+j],sc(rm(t,B[j]),-1));A=ynorm(A)}return [ynorm(C),A]}
  function ygcd(A,B){count.gcdQueries++;while(B.length){let r=ydiv(A,B)[1];A=B;B=r}let i=inv(A[A.length-1]);return A.map(c=>rm(c,i))}
  return {F,rr,rm,interp,compose,test,yprod,ygcd};
 }
 const igcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a},lcm=(a,b)=>a/igcd(a,b)*b;
 function primes(n){let out=[];for(let r=2;r*r<=n;r++)if(n%r===0){out.push(r);while(n%r===0)n/=r}if(n>1)out.push(n);return out}
 function mapFixture(next,coordinates){
  let n=next.length,roots=Array.from({length:n},(_,i)=>i+1),{F,interp,compose,test,yprod,ygcd}=algebra(roots),f=interp(next.map(i=>roots[i])),coords=coordinates.map(a=>interp(a));
  const mpow=(j)=>{let R=[0,1],B=f;while(j){if(j%2)R=compose(B,R);j=Math.floor(j/2);if(j)B=compose(B,B)}return R};
  const moved=g=>coords.map(a=>test(add(compose(a,g),sc(a,-1)))).some(Boolean);
  try{
   if(!moved(f))throw Error("fixture identity");
   let b=Math.ceil(Math.sqrt(n)),c=Math.ceil(n/b),baby=Array.from({length:b},(_,i)=>mpow(i)),giant=Array.from({length:c},(_,i)=>mpow((i+1)*b)),d=1;
   for(let a of coords){
    let B=baby.map((x,i)=>({i,val:compose(a,x)})),G=giant.map((x,j)=>({i:(j+1)*b,val:compose(a,x)}));
    const common=(X,Y)=>ygcd(yprod(X.map(t=>t.val)),yprod(Y.map(t=>t.val))).length>1;
    ok(common(B,G),"cyclic-point common root");
    while(B.length>1){let l=Math.floor(B.length/2),X=B.slice(0,l);B=common(X,G)?X:B.slice(l)}
    while(G.length>1){let l=Math.floor(G.length/2),X=G.slice(0,l);G=common(B,X)?X:G.slice(l)}
    ok(eq(B[0].val,G[0].val),"batched found global coordinate equality");
    let t=G[0].i-B[0].i;ok(t>0&&t<2*n,"period difference bound");d=lcm(d,t);count.coordinatePeriods++;
   }
   ok(!moved(mpow(d)),"global permutation after cyclic cancellation");
   let found=false;for(let r of primes(d)){while(d%r===0){let g=mpow(d/r);if(!moved(g)){d/=r;continue}
    const vals=roots.map(t=>ev(g,t));ok(new Set(vals).size===n,"permutation");
    for(let i=0;i<n;i++){let t=roots[i];for(let j=0;j<r;j++)t=ev(g,t);ok(t===roots[i]&&vals[i]!==roots[i],"free prime action")}
    ok(n%r===0,"prime divides actual rank");found=true;break}if(found)break}
   ok(found,"prime extraction");count.periods++;
  }catch(e){if(!e.cut)throw e;ok(e.cut.length>1&&e.cut.length<F.length&&!div(F,e.cut)[1].length,"verified proper chart cut");count.lowerCuts++}
  count.maps++;
 }
 for(let n of [5,7,9,12,15,21,24,30])mapFixture(Array.from({length:n},(_,i)=>(i+1)%n),[Array.from({length:n},(_,i)=>i+1)]);
 // One global cycle, but coordinate periods 2 and 3. Individual scalar
 // collision is not a joint collision; lcm resolves this exactly.
 mapFixture(Array.from({length:6},(_,i)=>(i+1)%6),[Array.from({length:6},(_,i)=>i%2),Array.from({length:6},(_,i)=>i%3)]);
 mapFixture([1,0,3,4,2,6,7,8,5],[Array.from({length:9},(_,i)=>i+1)]);
 mapFixture([1,2,0,0,3,4,2,6],[Array.from({length:8},(_,i)=>i+1)]);
 mapFixture([0,2,3,1,1],[Array.from({length:5},(_,i)=>i+1)]);
 // Exact moments-to-pushforward on an independently described triangular
 // set, with variable second-coordinate roots and monic basis x^i y^j.
 function solve(A,b){let C=A.map((a,i)=>a.concat(b[i])),n=A.length;for(let i=0;i<n;i++){let j=i;while(j<n&&!C[j][i])j++;if(j===n)throw Error("singular pairing");[C[i],C[j]]=[C[j],C[i]];let u=iv(C[i][i]);C[i]=C[i].map(x=>mod(x*u));for(j=0;j<n;j++)if(j!==i&&C[j][i]){let t=C[j][i];C[j]=C[j].map((x,k)=>mod(x-t*C[i][k]))}}return C.map(a=>a[n])}
 const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
 function push(indices,weights){
  let pts=Array.from({length:12},(_,i)=>[1+Math.floor(i/4),11+7*Math.floor(i/4)+i%4]),V=pts.map(([x,y])=>Array.from({length:12},(_,i)=>mod(pow(x,Math.floor(i/4))*pow(y,i%4))));
  let n=indices.length,roots=Array.from({length:n},(_,i)=>i+1),{interp,rm}=algebra(roots),fx=interp(indices.map(i=>pts[i][0])),fy=interp(indices.map(i=>pts[i][1])),w=interp(weights),G=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>mod(V.reduce((s,a)=>s+a[i]*a[j],0))));
  let moments=[];for(let i=0;i<3;i++)for(let j=0;j<4;j++){let v=w;for(let k=0;k<i;k++)v=rm(v,fx);for(let k=0;k<j;k++)v=rm(v,fy);moments.push(mod(roots.reduce((s,t)=>s+ev(v,t),0)))}
  let c=solve(G,moments),got=V.map(a=>dot(a,c)),want=pts.map((_,j)=>mod(indices.reduce((s,t,i)=>s+(t===j?weights[i]:0),0)));
  ok(JSON.stringify(got)===JSON.stringify(want),"trace-adjoint pushforward");
  count.pushforwards++;
 }
 push([0,1,2,3,4,5,6,7,8,9,10,11],Array(12).fill(1));push([2,4,8,10,11],Array(5).fill(1));push([1,1,3,4,7,7,7,8,10],Array(9).fill(1));push([2,1,3,0,7,5,6,4,8,10,9,11],Array.from({length:12},(_,i)=>i+1));
 // Groupoid: spanning-tree transports vs exhaustive loop closure in small
 // explicitly represented permutation graphs (not a large factoring call).
 const id=n=>Array.from({length:n},(_,i)=>i),comp=(a,b)=>b.map(i=>a[i]),inv=a=>{let b=[];a.forEach((v,i)=>b[v]=i);return b},same=(a,b)=>a.every((x,i)=>x===b[i]);
 function group(n,v,edges,expect){
  let E=edges.flatMap(([i,j,f])=>[[i,j,f],[j,i,inv(f)]]),T=Array(v).fill(null),bad=false;
  for(let root=0;root<v;root++)if(T[root]===null){T[root]=id(n);let q=[root];for(let x=0;x<q.length;x++)for(let [i,j,f] of E)if(i===q[x]){let a=comp(f,T[i]);if(T[j]===null){T[j]=a;q.push(j)}else if(!same(T[j],a))bad=true}}
  let brute=false;for(let root=0;root<v;root++){let q=[[root,id(n)]],seen=new Set();for(let x=0;x<q.length;x++){let [i,a]=q[x],k=i+":"+a.join(",");if(seen.has(k))continue;seen.add(k);if(i===root&&!same(a,id(n)))brute=true;for(let [j,t,f] of E)if(j===i)q.push([t,comp(f,a)])}}
  ok(bad===brute&&bad===expect,"all composed bijections");count.groupoids++;
 }
 group(4,3,[[0,1,[1,0,2,3]],[1,2,[0,2,1,3]],[0,2,[2,0,1,3]]],false);
 group(4,3,[[0,1,[1,0,2,3]],[1,2,[0,2,1,3]],[0,2,id(4)]],true);
 group(5,2,[[0,1,id(5)],[0,1,[1,2,3,4,0]]],true);group(3,3,[[0,1,[1,2,0]]],false);
 // All 3-colour assignments to the ten triples of a 5-set.
 let tris=[],faces=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)tris.push([i,j,k]);
 for(let i=0;i<5;i++)faces.push(tris.flatMap((T,j)=>T.includes(i)?[]:[j]));
 for(let u=0;u<3**10;u++){let a=Array.from({length:10},(_,i)=>Math.floor(u/3**i)%3),mixed=faces.map(F=>new Set(F.map(j=>a[j])).size>1);if(mixed[4]){ok(mixed.slice(0,4).some(Boolean),"another mixed face");count.facePatterns++}}
 // Exact mass-charging invariant on many arbitrary refinement histories.
 let seed=317;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let trial=0;trial<80;trial++){let N=120,parts=[],i=0,prior=Array(N).fill(Infinity);while(i<N){let k=Math.min(N-i,8+rand(25));parts.push(Array.from({length:k},(_,j)=>i+j));i+=k}
  for(let step=0;step<80;step++){let m=Math.min(...parts.map(a=>a.length));if(m<=1)break;
   let possible=parts.map((a,i)=>a.length>m?i:-1).filter(i=>i>=0);
   if(possible.length&&rand(3)>0){let j=possible[rand(possible.length)],S=parts[j],T=S.slice(0,m),U=S.slice(m);parts.splice(j,1,T,U);
    if(2*U.length<=m){count.halvings++}
    else{for(let z of T){ok(3*m<=2*prior[z],"successive nonhalving mass charges shrink by 2/3");prior[z]=m}count.chargeEvents++}
   }else{let j=rand(parts.length),S=parts[j],k=1+rand(S.length-1);parts.splice(j,1,S.slice(0,k),S.slice(k));}
  }
 }
 const R=(a,b=1n)=>[BigInt(a),BigInt(b)],plus=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],minus=(x,y)=>plus(x,[-y[0],y[1]]),times=(x,y)=>[x[0]*y[0],x[1]*y[1]],lt=(x,y)=>x[0]*y[1]<y[0]*x[1],equal=(x,y)=>x[0]*y[1]===y[0]*x[1];
 let A=R(631,94),k=R(57,200),gamma=R(886,1081),tau=R(11,20);
 ok(equal(plus(R(4),times(R(27,4),R(170,423))),A),"full fifth cutoff");count.ledger++;
 for(const t of [minus(plus(R(5),R(349,188)),k),minus(plus(R(5),R(29,16)),k),plus(R(9,2),times(R(9,2),R(49,100))),plus(R(9,2),times(R(23,4),R(48,125))),plus(minus(R(11,2),k),times(R(15,2),R(199,1000))),minus(R(27,4),k),minus(minus(R(8),gamma),tau),minus(R(53,8),k)]){ok(lt(t,A),"cumulative tariff");count.ledger++}
 ok(equal(minus(R(1,2),R(199,1000)),R(301,1000)),"isolated large prime");count.ledger++;
 return count;
}
console.log(JSON.stringify(verify()));
