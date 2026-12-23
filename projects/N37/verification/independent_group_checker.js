const result = (function(){

const B=128, par=n=>{let p=0;for(;n;n>>=1)p^=n&1;return p};
const db=k=>{const a=Array(2*k+1).fill(0),w=[];function f(t,p){if(t>k){if(k%p===0)w.push(...a.slice(1,p+1));return;}a[t]=a[t-p];f(t+1,p);for(let j=a[t-p]+1;j<2;j++){a[t]=j;f(t+1,t)}}f(1,1);return w};
const d=db(7);const cut=[];for(let i=0;i<B;i++)if(Array.from({length:6},(_,j)=>d[(i+j)%B]).join("")==="000000")cut.push(i+3);
const R=cut.map(c=>Array.from({length:B},(_,s)=>d[(c+s)%B]));
const L=(b,h)=>((b&1)&(h&1)&((h>>1)&1))^par((b>>1)&h);
let seed=7654321;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%n}
let exact=0, mixed=0, maxDisc=0; 
function disc(w){let n=w.length,k=w.reduce((a,b)=>a+b,0),s=0,lo=0,hi=0;for(let a of w){s+=a*n-k;lo=Math.min(lo,s);hi=Math.max(hi,s)}return (hi-lo)/n}
for(let r=2;r<=6;r++){
  const m=1<<r,q=B*m,p=2*m;
  const letter=(b,e,i)=>{let h=Math.floor(i/B),s=i%B;return 2*h+R[e^L(b,h)][s]};
  // Each candidate is generated directly from actual cross-parent text, sampled at arbitrary offset.
  for(let it=0;it<150;it++){
    const a=rand(q),t=it%3===0?1+rand(2*q+1):it%3===1?1+rand(2*B):q+rand(q+1);
    let D=Math.ceil((a+t)/q),b0=rand(p),s0=rand(B),u0=rand(2),u1=rand(2);
    const v=Array.from({length:t},(_,i)=>{let k=Math.floor((a+i)/q),s=s0+k;return letter((b0+Math.floor(s/B))%p,R[s<B?u0:u1][s%B],(a+i)%q)});
    // Independent direct pattern matching for each parent separately.
    function allowed(k,b){let mask=3,start=Math.max(0,a-k*q),end=Math.min(q,a+t-k*q);for(let i=start;i<end&&mask;i++){for(let e=0;e<2;e++)if((mask&(1<<e))&&letter(b,e,i)!==v[k*q+i-a])mask&=~(1<<e)}return mask}
    const grouped=[];
    for(let b=0;b<p;b++){
      const masks=[...Array(D)].map((_,k)=>allowed(k,b)),next=[...Array(D)].map((_,k)=>allowed(k,(b+1)%p));
      // compare direct group counts for every combination of higher code choices
      const direct=(x,y)=>{let c=0;for(let s=0;s<B;s++){let ok=true;for(let k=0;k<D;k++){let u=s+k,mask=u<B?masks[k]:next[k],e=R[u<B?x:y][u%B];if(!(mask&(1<<e))){ok=false;break;}}c+=Number(ok)}return c}
      const k=masks.filter(x=>x!==3).length;let pred=masks.includes(0)?0:B/(1<<k);
      for(let s=B-D+1;s<B;s++){let art=true,tru=true;for(let j=0;j<D;j++){let u=s+j,e=R[0][u%B];art&&=Boolean(masks[j]&(1<<e));tru&&=Boolean((u<B?masks:next)[j]&(1<<e))}pred+=Number(tru)-Number(art)}
      for(let x=0;x<2;x++)for(let y=0;y<2;y++){if(direct(x,y)!==pred)throw Error("seam count mismatch");exact++}
      grouped.push(pred);
    }
    maxDisc=Math.max(maxDisc,disc(grouped));if(disc(grouped)>48*(B+4))throw Error("disc");mixed++;
  }
}
return {exactGroupComparisons:exact,patterns:mixed,maxGroupedDiscrepancy:maxDisc,seedFinal:seed};
})();
console.log(JSON.stringify(result,null,2));
