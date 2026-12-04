import{existsSync as ex,mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from"node:fs";
const U=0,W=1,B=2,NG=-1e30,TOT=520000000,IA=Int32Array,UA=Uint8Array,FA=Float64Array;
const pc=s=>{s=(s||"").trim();if(!s||s==="0")return new IA(0);const o=[];for(const p of s.split(/\s+/)){const v=+p;if(v>0)o.push(v)}return IA.from(o)};
const pp=t=>{const a=t.split(/\r?\n/);let i=0;while(!a[i].trim())i++;const h=a[i++].trim().split(/\s+/),Wd=+h[0],Ht=+h[1],rc=[],cc=[];for(let r=0;r<Ht;r++)rc.push(pc(a[i++]));for(let c=0;c<Wd;c++)cc.push(pc(a[i++]));return{W:Wd,H:Ht,rc,cc}};
const la=(a,b)=>a<NG*.5?b:b<NG*.5?a:a>b?a+Math.log1p(Math.exp(b-a)):b+Math.log1p(Math.exp(a-b));
const mix=(a,b)=>{let x=(Math.imul(a^0x9e3779b9,0x85ebca6b)^Math.imul(b^0xc2b2ae35,0x27d4eb2d))|0;x^=x>>>15;x=Math.imul(x,0x2c1b3c6d);x^=x>>>12;return x>>>0};
function vf(S,g){const cl=S.clue,cs=S.cells;for(let li=0;li<S.nL;li++){const c=cl[li],L=cs[li];let k=0,rn=0;for(let j=0;j<L.length;j++){const v=g[L[j]];if(v===B)rn++;else if(v===W){if(rn){if(k>=c.length||c[k]!==rn)return false;k++;rn=0}}else return false}if(rn){if(k>=c.length||c[k]!==rn)return false;k++}if(k!==c.length)return false}return true}
function mkS(P,bg){const Wd=P.W,Ht=P.H,N=Wd*Ht,nL=Ht+Wd,S={W:Wd,H:Ht,N,nL,bg,wu:0,hit:false,cf:0,rl:0,rs:false,sol:null,bd:-1,pg:null,pm:null};
S.clue=[];S.len=new IA(nL);S.slack=new IA(nL);S.ends=[];S.tot=new IA(nL);S.cells=[];S.wt=new IA(nL).fill(1);
let mL=Math.max(Wd,Ht),mD=1;
for(let li=0;li<nL;li++){const rw=li<Ht,cl=rw?P.rc[li]:P.cc[li-Ht],L=rw?Wd:Ht,K=cl.length;S.clue.push(cl);S.len[li]=L;const en=new IA(K+1);let ac=0,sm=0;for(let b=0;b<K;b++){en[b]=ac;ac+=cl[b]+1;sm+=cl[b]}en[K]=ac;S.ends.push(en);S.tot[li]=sm;const sl=L+1-ac;S.slack[li]=sl;if(sl>=0&&K*(sl+1)+sl+1>mD)mD=(K+1)*(sl+1);const cs=new IA(L);if(rw)for(let c=0;c<L;c++)cs[c]=li*Wd+c;else for(let r=0;r<L;r++)cs[r]=r*Wd+li-Ht;S.cells.push(cs)}
S.cR=new IA(N);S.cC=new IA(N);for(let i=0;i<N;i++){S.cR[i]=(i/Wd)|0;S.cC[i]=i-S.cR[i]*Wd}
S.st=new UA(mL+1);S.pfW=new IA(mL+2);S.cnW=new UA(mL+1);S.dfB=new IA(mL+2);S.fw=new UA(mD);S.bw=new UA(mD);S.bf=new FA(mD);S.bb=new FA(mD);S.lgW=new FA(mL+2);S.lgB=new FA(mL+2);S.pLB=new FA(mL+2);S.pFW=new IA(mL+2);S.pWh=new FA(mL+1);S.pin=new FA(mL);S.pout=new FA(mL);S.mR=new FA(N);S.mC=new FA(N);S.cand=new UA(N);S.inQ=new UA(nL);S.q=new IA(nL+4);S.qh=0;S.qt=0;S.best=new UA(N);S.gB=new UA(N);S.gW=new UA(N);S.mB=new IA(2*nL);S.mW=new IA(2*nL);S.cc=new IA(N);S.cs2=new IA(N);S.rsc=new IA(Ht);S.csc=new IA(Wd);return S}
const enq=(S,li)=>{if(!S.inQ[li]){S.inQ[li]=1;S.q[S.qt]=li;S.qt=(S.qt+1)%S.q.length}};
const deq=S=>{const li=S.q[S.qh];S.inQ[li]=0;S.qh=(S.qh+1)%S.q.length;return li};
const clQ=S=>{let i=S.qh;while(i!==S.qt){S.inQ[S.q[i]]=0;i=(i+1)%S.q.length}S.qh=S.qt=0};
const unkN=(S,m)=>{let t=0;for(let r=0;r<S.H;r++)t+=m[r];return t};
function recB(S,g,m){const d=S.N-unkN(S,m);if(d>S.bd){S.bd=d;S.best.set(g)}}
function cmt(S,li,st,g,m){const nL=S.nL,cs=S.cells[li],tot=S.tot,H=S.H;for(let i=0;i<cs.length;i++){const idx=cs[i],nv=st[i];if(g[idx]!==nv){g[idx]=nv;const r=S.cR[idx],c2=H+S.cC[idx];m[r]--;m[c2]--;if(nv===B){m[nL+r]++;m[nL+c2]++}const xo=li<H?c2:r;if(m[nL+xo]>tot[xo]||m[nL+xo]+m[xo]<tot[xo])return false;enq(S,xo)}}return true}
function sl1(S,li,g,m){const nL=S.nL,cl=S.clue[li],K=cl.length,sl=S.slack[li],cs=S.cells[li],L=cs.length;if(sl<0)return -1;const unk=m[li],blk=m[nL+li],tot=S.tot[li];if(blk>tot||blk+unk<tot)return -1;const st=S.st;for(let i=0;i<L;i++)st[i]=g[cs[i]];
if(blk===tot){S.wu+=L;let ch=0;for(let i=0;i<L;i++){if(st[i]===U){st[i]=W;ch++}else if(K===0&&st[i]===B)return -1}
if(K>0){let b=0,rn=0;for(let i=0;i<L;i++){if(st[i]===B)rn++;else if(rn){if(b>=K||cl[b]!==rn)return -1;b++;rn=0}}if(rn){if(b>=K||cl[b]!==rn)return -1;b++}if(b!==K)return -1}
if(ch>0&&!cmt(S,li,st,g,m))return -1;return ch}
if(blk+unk===tot){S.wu+=L;let ch=0;for(let i=0;i<L;i++)if(st[i]===U){st[i]=B;ch++}
let b=0,rn=0;for(let i=0;i<L;i++){if(st[i]===B)rn++;else if(rn){if(b>=K||cl[b]!==rn)return -1;b++;rn=0}}if(rn){if(b>=K||cl[b]!==rn)return -1;b++}if(b!==K)return -1;
if(ch>0&&!cmt(S,li,st,g,m))return -1;return ch}
if(sl===0){S.wu+=L;let pos=0,ch=0;for(let b=0;b<K;b++){const ln=cl[b];for(let t=0;t<ln;t++,pos++){if(st[pos]===W)return -1;if(st[pos]===U){st[pos]=B;ch++}}if(pos<L){if(st[pos]===B)return -1;if(st[pos]===U){st[pos]=W;ch++}pos++}}
if(ch>0&&!cmt(S,li,st,g,m))return -1;return ch}
st[L]=W;const pf=S.pfW;pf[0]=0;for(let i=0;i<=L;i++)pf[i+1]=pf[i]+(st[i]===W?1:0);
const sd=sl+1,ds=(K+1)*sd;S.wu+=ds;const en=S.ends[li],fw=S.fw;
fw[0]=1;for(let s=1;s<=sl;s++)fw[s]=fw[s-1]&&st[s-1]!==B?1:0;
for(let k=1;k<=K;k++){const ln=cl[k-1],be=en[k],ro=k*sd,po=ro-sd;let pv=0;for(let s=0;s<=sl;s++){const j=be+s;let ok=0;if(st[j-1]!==B){if(pv)ok=1;else if(fw[po+s]){const p=j-1-ln;if(pf[p+ln]===pf[p])ok=1}}fw[ro+s]=ok;pv=ok}}
if(!fw[K*sd+sl])return -1;
const bw=S.bw;bw.fill(0,0,ds);bw[K*sd+sl]=1;const cn=S.cnW,df=S.dfB;cn.fill(0,0,L+1);df.fill(0,0,L+1);
for(let k=K;k>=0;k--){const ro=k*sd,be=en[k],ln=k>0?cl[k-1]:0,po=ro-sd;for(let s=sl;s>=0;s--){if(!bw[ro+s])continue;const j=be+s;if(!j)continue;const sep=j-1;if(st[sep]===B)continue;if(s>0&&fw[ro+s-1]){bw[ro+s-1]=1;cn[sep]=1}if(k>0&&fw[po+s]){const p=sep-ln;if(pf[p+ln]===pf[p]){bw[po+s]=1;cn[sep]=1;df[p]++;df[sep]--}}}}
let ch=0,rb=0;for(let i=0;i<L;i++){rb+=df[i];const wo=cn[i]!==0,bo=rb>0;let ns;if(wo&&bo)ns=U;else if(wo)ns=W;else if(bo)ns=B;else return -1;if(ns!==st[i]){st[i]=ns;ch++}}
if(ch>0&&!cmt(S,li,st,g,m))return -1;return ch}
function prop(S,g,m){let t=0;while(S.qh!==S.qt){if(S.wu>=S.bg){S.hit=true;clQ(S);return t}const li=deq(S),r=sl1(S,li,g,m);if(r<0){S.wt[li]++;clQ(S);return -1}t+=r}return t}
function setC(S,idx,v,g,m){const r=S.cR[idx],c2=S.H+S.cC[idx],nL=S.nL,tot=S.tot;g[idx]=v;m[r]--;m[c2]--;if(v===B){m[nL+r]++;m[nL+c2]++}if(m[nL+r]>tot[r]||m[nL+r]+m[r]<tot[r]||m[nL+c2]>tot[c2]||m[nL+c2]+m[c2]<tot[c2])return -1;enq(S,r);enq(S,c2);const res=prop(S,g,m);return res<0?-1:res+1}
function lm(S,li,pin,out){const L=S.len[li],cl=S.clue[li],K=cl.length,sl=S.slack[li],st=S.st,lw=S.lgW,lb=S.lgB,plb=S.pLB,pfw=S.pFW;
for(let i=0;i<L;i++){const s=st[i];if(s===W){lw[i]=0;lb[i]=NG}else if(s===B){lw[i]=NG;lb[i]=0}else{let p=pin[i];p=p<1e-6?1e-6:p>1-1e-6?1-1e-6:p;lb[i]=Math.log(p);lw[i]=Math.log(1-p)}}
lw[L]=0;lb[L]=NG;plb[0]=0;pfw[0]=0;for(let i=0;i<=L;i++){plb[i+1]=plb[i]+(lb[i]<=NG*.5?0:lb[i]);pfw[i+1]=pfw[i]+(st[i]===W?1:0)}
const sd=sl+1,ds=(K+1)*sd;S.wu+=ds*6;const en=S.ends[li],bf=S.bf,bb=S.bb;bf.fill(NG,0,ds);bb.fill(NG,0,ds);bf[0]=0;
for(let s=1;s<=sl;s++)if(bf[s-1]>NG*.5&&lw[s-1]>NG*.5)bf[s]=bf[s-1]+lw[s-1];
for(let k=1;k<=K;k++){const ln=cl[k-1],be=en[k],ro=k*sd,po=ro-sd;for(let s=0;s<=sl;s++){const j=be+s,sep=j-1;if(lw[sep]<=NG*.5)continue;let v=NG;if(s>0&&bf[ro+s-1]>NG*.5)v=bf[ro+s-1]+lw[sep];if(bf[po+s]>NG*.5){const p=sep-ln;if(pfw[sep]===pfw[p])v=la(v,bf[po+s]+(plb[sep]-plb[p])+lw[sep])}bf[ro+s]=v}}
const lz=bf[K*sd+sl];if(lz<=NG*.5)return false;bb[K*sd+sl]=0;
for(let k=K;k>=0;k--){const ro=k*sd,be=en[k],ln=k>0?cl[k-1]:0,po=ro-sd;for(let s=sl;s>=0;s--){const bv=bb[ro+s];if(bv<=NG*.5)continue;const j=be+s;if(!j)continue;const sep=j-1;if(lw[sep]<=NG*.5)continue;if(s>0&&bf[ro+s-1]>NG*.5)bb[ro+s-1]=la(bb[ro+s-1],bv+lw[sep]);if(k>0&&bf[po+s]>NG*.5){const p=sep-ln;if(pfw[sep]===pfw[p])bb[po+s]=la(bb[po+s],bv+(plb[sep]-plb[p])+lw[sep])}}}
const pw=S.pWh;pw.fill(0,0,L+1);
for(let k=0;k<=K;k++){const ro=k*sd,be=en[k];for(let s=0;s<=sl;s++){const j=be+s;if(!j||j>L)continue;const fv=bf[ro+s],bv=bb[ro+s];if(fv>NG*.5&&bv>NG*.5)pw[j-1]+=Math.exp(fv+bv-lz)}}
for(let i=0;i<L;i++){let w=pw[i];w=w<0?0:w>1?1:w;out[i]=1-w}return true}
const bel=(S,i)=>{const a=S.mR[i],b=S.mC[i],num=a*b,den=num+(1-a)*(1-b);return den>0?num/den:.5};
function sweep(S,g,m,damp,cf,lim){const H=S.H,Wd=S.W,nL=S.nL,mR=S.mR,mC=S.mC,st=S.st,pin=S.pin,out=S.pout;
for(let t=0;t<nL;t++){const li=cf?(t<Wd?H+t:t-Wd):t;if(m[li]===0)continue;if(S.wu>=lim||S.wu>=S.bg)return"budget";const cs=S.cells[li],inM=li<H?mC:mR,outM=li<H?mR:mC;
for(let j=0;j<cs.length;j++){const idx=cs[j],s=g[idx];st[j]=s;pin[j]=s===U?inM[idx]:s===B?1:0}
if(!lm(S,li,pin,out))return"contradiction";
for(let j=0;j<cs.length;j++){const idx=cs[j];if(g[idx]!==U)continue;let post=out[j];post=post<1e-6?1e-6:post>1-1e-6?1-1e-6:post;let inc=pin[j];inc=inc<1e-6?1e-6:inc>1-1e-6?1-1e-6:inc;const num=post*(1-inc),den=num+(1-post)*inc,ext=den>0?num/den:.5;outM[idx]=damp*outM[idx]+(1-damp)*ext}}
for(let i=0;i<S.N;i++){if(g[i]!==U)S.cand[i]=g[i];else{const a=mR[i],b=mC[i],num=a*b,den=num+(1-a)*(1-b);S.cand[i]=(den>0?num/den:.5)>=.5?B:W}}
if(vf(S,S.cand)){S.sol=S.cand.slice();return"solved"}return"ok"}
function freeze(S,rg,rm,th,cap){const g=rg.slice(),m=rm.slice(),rk=[];
for(let i=0;i<S.N;i++){if(g[i]!==U)continue;const b=bel(S,i),cf2=Math.abs(b-.5);if(cf2>=th)rk.push([cf2,i,b>=.5?B:W])}
if(!rk.length)return false;rk.sort((x,y)=>y[0]-x[0]||x[1]-y[1]);
for(let i=0;i<rk.length;i++){const idx=rk[i][1],v=rk[i][2];if(g[idx]!==U)continue;const gb=g.slice(),mb=m.slice(),res=setC(S,idx,v,g,m);if(S.hit)return false;if(res<0){g.set(gb);m.set(mb);break}}
const rem=unkN(S,m);recB(S,g,m);
if(rem===0){if(vf(S,g)){S.sol=g.slice();return true}return false}
if(rem<=cap){S.cf=0;S.rs=false;S.rl=450;if(dfs(S,g.slice(),m.slice(),0,0)&&S.sol)return true}
return false}
function decimate(S,rg,rm,cfg,lim){const g=rg.slice(),m=rm.slice();S.mR.fill(.5);S.mC.fill(.5);
for(let step=0;step<15;step++){
if(S.wu>=lim||S.wu>=S.bg)return false;
let rem=unkN(S,m);
if(rem===0){if(vf(S,g)){S.sol=g.slice();return true}return false}
const iters=step===0?cfg[0]:cfg[1];let st="ok";
for(let it=0;it<iters;it++){st=sweep(S,g,m,cfg[2],cfg[3]===1,lim);if(st!=="ok")break}
if(st==="solved")return true;
if(st==="contradiction"||st==="budget")return false;
if(step===0){if(freeze(S,g,m,.4999,420))return true;if(S.hit||S.wu>=lim)return false}
rem=unkN(S,m);
if(rem<=cfg[7]){S.cf=0;S.rs=false;S.rl=450;if(dfs(S,g.slice(),m.slice(),0,0)&&S.sol)return true;return false}
const rk=[];let sharp=0;
for(let i=0;i<S.N;i++){if(g[i]!==U)continue;const b=bel(S,i),cf2=Math.abs(b-.5);if(cf2>=.49)sharp++;rk.push([cf2,i,b>=.5?B:W])}
if(step===0&&sharp*50<rk.length)return false;
rk.sort((x,y)=>y[0]-x[0]||x[1]-y[1]);
const target=Math.max(1,Math.min(cfg[4],Math.floor(rk.length*cfg[5])));let fixed=0;
for(let i=0;i<rk.length&&fixed<target;i++){const cf2=rk[i][0],idx=rk[i][1],v=rk[i][2];if(g[idx]!==U)continue;if(fixed>0&&cf2<cfg[6])break;
const gb=g.slice(),mb=m.slice(),res=setC(S,idx,v,g,m);if(S.hit)return false;
if(res<0){g.set(gb);m.set(mb);const opp=v===B?W:B;if(setC(S,idx,opp,g,m)<0)return false;if(S.hit)return false}
fixed++;recB(S,g,m);
if(unkN(S,m)===0){if(vf(S,g)){S.sol=g.slice();return true}return false}}
}
return false}
function selC(S,g,m,maxC,rid,depth){const H=S.H,Wd=S.W,lw=S.wt,slk=S.slack,cells=S.cc,scores=S.cs2,rs=S.rsc,cs3=S.csc;
for(let r=0;r<H;r++){const u=m[r];rs[r]=u===0?0:((1200/(u+2))|0)+((400/(slk[r]+2))|0)+lw[r]*12}
for(let c=0;c<Wd;c++){const u=m[H+c];cs3[c]=u===0?0:((1200/(u+2))|0)+((400/(slk[H+c]+2))|0)+lw[H+c]*12}
const jit=rid>=2&&depth<=2;let cnt=0;
for(let r=0;r<H;r++){if(m[r]===0)continue;const base=r*Wd;
for(let c=0;c<Wd;c++){const idx=base+c;if(g[idx]!==U)continue;let sc=rs[r]+cs3[c];
if(r===0||r===H-1)sc+=40;else{if(g[idx-Wd]!==U)sc+=g[idx-Wd]===B?90:45;if(g[idx+Wd]!==U)sc+=g[idx+Wd]===B?90:45}
if(c===0||c===Wd-1)sc+=40;else{if(g[idx-1]!==U)sc+=g[idx-1]===B?90:45;if(g[idx+1]!==U)sc+=g[idx+1]===B?90:45}
if(jit)sc+=mix(rid*29+depth,idx)&127;
cells[cnt]=idx;scores[cnt]=sc;cnt++}}
const k=cnt<maxC?cnt:maxC;
for(let i=0;i<k;i++){let bi=i,bs=scores[i],bc=cells[i];for(let j=i+1;j<cnt;j++){const sc=scores[j];if(sc>bs||(sc===bs&&cells[j]<bc)){bi=j;bs=sc;bc=cells[j]}}if(bi!==i){cells[bi]=cells[i];scores[bi]=scores[i];cells[i]=bc;scores[i]=bs}}
return k}
function probe(S,g,m,depth,rid){const N=S.N,maxC=depth===0?28:depth<=3?14:depth<=8?8:5,maxR=depth===0?12:3,gB=S.gB,gW=S.gW,mB=S.mB,mW=S.mW;
for(let round=0;round<maxR;round++){
if(S.wu>=S.bg){S.hit=true;return{st:"budget"}}
if(unkN(S,m)===0)return{st:"solved"};
const k=selC(S,g,m,maxC,rid,depth);if(k===0)return{st:"solved"};
let bCell=S.cc[0],bScore=-1,bF=B,bS=W,g1=null,m1=null,g2=null,m2=null,forced=false;
for(let i=0;i<k;i++){
if(S.wu>=S.bg){S.hit=true;return{st:"budget"}}
const cell=S.cc[i];if(g[cell]!==U)continue;
gB.set(g);mB.set(m);const gainB=setC(S,cell,B,gB,mB);if(S.hit)return{st:"budget"};
if(gainB<0){if(setC(S,cell,W,g,m)<0)return{st:"contradiction"};forced=true;if(unkN(S,m)===0)return{st:"solved"};continue}
if(unkN(S,mB)===0){g.set(gB);m.set(mB);return{st:"solved"}}
gW.set(g);mW.set(m);const gainW=setC(S,cell,W,gW,mW);if(S.hit)return{st:"budget"};
if(gainW<0){g.set(gB);m.set(mB);forced=true;continue}
if(unkN(S,mW)===0){g.set(gW);m.set(mW);return{st:"solved"}}
let inter=0;
for(let idx=0;idx<N;idx++){if(g[idx]===U){const mg2=gB[idx]===gW[idx]?gB[idx]:U;if(mg2!==U){g[idx]=mg2;const r=S.cR[idx],c=S.cC[idx];m[r]--;m[S.H+c]--;if(mg2===B){m[S.nL+r]++;m[S.nL+S.H+c]++}enq(S,r);enq(S,S.H+c);inter++}}}
if(inter>0){if(prop(S,g,m)<0)return{st:"contradiction"};forced=true;if(unkN(S,m)===0)return{st:"solved"};continue}
const mn=gainB<gainW?gainB:gainW,mx=gainB>gainW?gainB:gainW,score=(mn+1)*(mx+2)+mn*4;
if(score>bScore){bScore=score;bCell=cell;const preferB=gainB>=gainW,flip=depth===0&&(rid&1)===1;bF=preferB!==flip?B:W;bS=bF===B?W:B;
if(!g1){g1=new UA(N);m1=new IA(S.nL*2);g2=new UA(N);m2=new IA(S.nL*2)}
if(bF===B){g1.set(gB);m1.set(mB);g2.set(gW);m2.set(mW)}else{g1.set(gW);m1.set(mW);g2.set(gB);m2.set(mB)}}}
if(!forced)return{st:"branch",cell:bCell,first:bF,second:bS,g1,m1,g2,m2}}
const k=selC(S,g,m,1,rid,depth);if(k===0)return{st:"solved"};
const cell=S.cc[0],first=(rid&1)===0?B:W;return{st:"branch",cell,first,second:first===B?W:B}}
function dfs(S,g,m,depth,rid){
if(S.hit||S.wu>=S.bg){S.hit=true;return false}
if(S.cf>=S.rl){S.rs=true;return false}
if(unkN(S,m)===0){S.sol=g.slice();return true}
recB(S,g,m);
const dec=probe(S,g,m,depth,rid);
if(dec.st==="solved"){S.sol=g.slice();return true}
if(dec.st==="contradiction"){S.cf++;return false}
if(dec.st==="budget")return false;
if(dec.g1){if(dfs(S,dec.g1,dec.m1,depth+1,rid))return true;if(S.hit||S.rs)return false;return dfs(S,dec.g2,dec.m2,depth+1,rid)}
const g1=g.slice(),m1=m.slice();
if(setC(S,dec.cell,dec.first,g1,m1)>=0){
if(unkN(S,m1)===0){S.sol=g1;return true}
if(dfs(S,g1,m1,depth+1,rid))return true;
if(S.hit||S.rs)return false}
else{S.cf++;if(S.cf>=S.rl){S.rs=true;return false}}
if(setC(S,dec.cell,dec.second,g,m)>=0){
if(unkN(S,m)===0){S.sol=g.slice();return true}
return dfs(S,g,m,depth+1,rid)}
S.cf++;return false}
function ph1(S){const g=new UA(S.N),m=new IA(S.nL*2);
for(let r=0;r<S.H;r++)m[r]=S.W;
for(let c=0;c<S.W;c++)m[S.H+c]=S.H;
for(let i=0;i<S.nL;i++)enq(S,i);
if(prop(S,g,m)<0){S.pg=g;S.pm=m;return -1}
recB(S,g,m);S.pg=g;S.pm=m;return unkN(S,m)}
const SCH=[[55,12,.5,0,24,.04,.48,360],[75,16,.65,1,10,.02,.495,380],[65,14,.4,1,6,.015,.495,400],[90,18,.72,0,4,.01,.498,420]];
const luby=i=>{let s=1,q=0;while(s<i+1){q++;s=2*s+1}while(s-1!==i){s=(s-1)>>1;q--;i%=s}return 1<<q};
function solve(S){const iu=unkN(S,S.pm);if(iu===0)return true;const rg=S.pg.slice(),rm=S.pm.slice();
if(iu>120){const lim=Math.floor(S.bg*.65);
for(let s=0;s<4;s++){if(S.wu>=lim||S.wu>=S.bg)break;S.hit=false;if(decimate(S,rg,rm,SCH[s],lim)&&S.sol)return true}
S.hit=false}
let rid=0;
while(!S.hit&&S.wu<S.bg){S.cf=0;S.rs=false;S.rl=28*luby(rid+1);if(dfs(S,rg.slice(),rm.slice(),0,rid)&&S.sol)return true;if(!S.rs&&!S.hit)break;rid++}
return false}
const fmt=(S,g)=>{let o="";for(let r=0;r<S.H;r++){const base=r*S.W;for(let c=0;c<S.W;c++)o+=g[base+c]===B?"#":".";o+="\n"}return o};
function main(){const iDir=process.env.MAKEFUN_INPUT_DIR||"/input",oDir=process.env.MAKEFUN_OUTPUT_DIR||"/output";
const ids=rd(iDir,{withFileTypes:true}).filter(d=>d.isDirectory()&&ex(iDir+"/"+d.name+"/puzzle.txt")).map(d=>d.name).sort();
const items=ids.map(id=>{const P=pp(rf(iDir+"/"+id+"/puzzle.txt","utf8"));return{id,P,area:P.W*P.H,s:null,unk:0,contra:false}});
let used=0;
for(const it of items){const s=mkS(it.P,5000000);const u=ph1(s);it.s=s;it.unk=u<0?s.N:u;it.contra=u<0;used+=s.wu}
const rem=Math.max(0,TOT-used);
const byBig=items.slice().sort((a,b)=>b.unk-a.unk||b.area-a.area||(a.id<b.id?-1:1));
const bigSet=new Set(byBig.slice(0,4).map(x=>x.id));
const grp=(group,pool)=>{const open=group.filter(it=>it.unk>0&&!it.contra).sort((a,b)=>a.unk-b.unk||(a.id<b.id?-1:1));
let pr=pool,wR=0;for(const it of open)wR+=it.unk*it.unk;
for(let i=0;i<open.length;i++){const it=open[i];const share=i===open.length-1?pr:Math.max(1000000,Math.floor(pr*it.unk*it.unk/wR));const s=it.s;s.bg=s.wu+Math.min(pr,share);s.hit=false;const before=s.wu;const ok=solve(s);pr=Math.max(0,pr-(s.wu-before));wR-=it.unk*it.unk;const grid=ok&&vf(s,s.sol)?s.sol:s.best;mk(oDir+"/"+it.id,{recursive:true});wf(oDir+"/"+it.id+"/solution.txt",fmt(s,grid),"utf8")}
return pr};
const left=grp(items.filter(it=>!bigSet.has(it.id)),Math.floor(rem*.3));
grp(items.filter(it=>bigSet.has(it.id)),rem-left);
for(const it of items){if(it.unk>0&&!it.contra)continue;const grid=it.unk===0?it.s.pg:it.s.best;mk(oDir+"/"+it.id,{recursive:true});wf(oDir+"/"+it.id+"/solution.txt",fmt(it.s,grid),"utf8")}}
main();
