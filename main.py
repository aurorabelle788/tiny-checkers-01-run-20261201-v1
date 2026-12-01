import json,os,urllib.request as u
E=os.environ["MAKEFUN_ENV_URL"]
R=[s>>2 for s in range(32)];F=[(s&3)*2+(R[s]&1) for s in range(32)]
def nb(s,d):
 r=R[s]+(1 if d<2 else -1);f=F[s]+(-1 if d%2==0 else 1)
 return r*4+f//2 if 0<=r<8 and 0<=f<8 else -1
S=[[nb(s,d) for d in range(4)] for s in range(32)]
D=[(0,1),(2,3),(0,1,2,3)];A=[0,0,2,4,7,11,16,0];MN=[];KG=[]
for s in range(32):
 r,f=R[s],F[s];MN.append(A[r]+(3 if 2<=r<=5 and 2<=f<=5 else 0)-(f==0 or f==7)+({2:8,4:4,6:8}.get(f,0) if r==0 else 0));KG.append(3*(min(f,7-f)+min(r,7-r))-6)
T={};KL=[[0]*2 for _ in range(128)];HS=[0]*2048
NN=0;LIM=20000;AB=0;M=4294967295;C=1<<42;Z=100000
def L(x):return x.bit_length()-1
def ev(B,W,K,sd):
 m=p=0;n=(B|W).bit_count()
 for X,g in((B,1),(W,-1)):
  while X:
   x=X&-X;s=L(x);X^=x;q=s if g>0 else 31-s;w=K>>s&1;m+=(130 if w else 100)*g;p+=(KG[q] if w else MN[q])*g
 s=m+p+m*(24-n)//96
 return s*(1,-1)[sd]
def jp(a,s,kg,sd,oc,th,tk,mv):
 an=0
 for d in D[2 if kg else sd]:
  q=S[s][d]
  if q<0:continue
  l=S[q][d]
  if l<0 or oc>>l&1:continue
  if th>>q&1==0:continue
  an=1;t=tk|1<<q
  if not kg and (l>27 if sd==0 else l<4):
   y=a|l<<5|t<<10|C;y not in mv and mv.append(y)
  else:jp(a,l,kg,sd,oc^1<<q,th^1<<q,t,mv)
 if not an and tk:
  y=a|s<<5|tk<<10;y not in mv and mv.append(y)
def gn(B,W,K,sd):
 us=B if sd==0 else W;th=W if sd==0 else B;oc=B|W;mv=[];m=us
 while m:
  x=m&-m;s=L(x);m^=x;jp(s,s,K>>s&1,sd,oc^x,th,0,mv)
 if mv:return mv
 m=us
 while m:
  x=m&-m;s=L(x);m^=x;kg=K>>s&1
  for d in D[2 if kg else sd]:
   t=S[s][d]
   if t>=0 and not oc>>t&1:mv.append(s|t<<5|(C if not kg and (t>27 if sd==0 else t<4) else 0))
 return mv
def mk(B,W,K,sd,q,lf,m):
 f=m&31;t=m>>5&31;c=m>>10&M;w=K>>f&1
 if sd==0:B=B^1<<f|1<<t;W&=~c
 else:W=W^1<<f|1<<t;B&=~c
 K&=~c
 if w:K^=1<<f|1<<t
 elif m>>42:K|=1<<t
 return B,W,K,1-sd,0 if c else q+1,lf-1
def sr(B,W,K,sd,q,lf,d,a,b,pl):
 global NN,AB
 NN+=1
 if NN>LIM:AB=1;return 0
 if q>39:return 0
 mv=gn(B,W,K,sd)
 if not mv:return pl-Z
 if lf<=0:return 0
 cp=mv[0]>>10
 if pl>127 or d<=0 and not cp:return ev(B,W,K,sd)
 if d<0:d=0
 k=(B,W,K,sd,q,lf);z=T.get(k);tm=-1
 if z:
  if z[1]>=d and (z[2]==1 or z[2]==2 and z[0]>=b or z[2]==3 and z[0]<=a):return z[0]
  tm=z[3]
 def ky(m):
  c=m>>10
  if m==tm:return 6000000
  if c:return 5000000+c.bit_count()*8+(m>>42)
  if m>>42:return 4000000
  return 3000001 if m==KL[pl][0] else 3000000 if m==KL[pl][1] else HS[sd*1024+(m&1023)]
 mv.sort(key=ky,reverse=True)
 a0=a;bs=-Z-1;bm=mv[0]
 for m in mv:
  s=-sr(*mk(B,W,K,sd,q,lf,m),d-1,-b,-a,pl+1)
  if AB:return 0
  if s>bs:bs=s;bm=m
  if s>a:a=s
  if a>=b:
   if not m>>10 and not m>>42:
    if KL[pl][0]!=m:KL[pl][1]=KL[pl][0];KL[pl][0]=m
    HS[sd*1024+(m&1023)]+=d*d+1
   break
 T[k]=(bs,d,3 if bs<=a0 else 2 if bs>=b else 1,bm)
 return bs
def pk(B,W,K,sd,s):
 p=[(ord(s[i+1])-49)*4+(ord(s[i])-97)//2 for i in range(0,len(s),2)];f=p[0];t=p[-1];c=0
 for i in range(len(p)-1):
  x=p[i];y=p[i+1]
  if abs(R[x]-R[y])==2:c|=1<<((R[x]+R[y])//2*4+(F[x]+F[y])//2//2)
 return f|t<<5|c<<10|(C if not K>>f&1 and (t>27 if sd==0 else t<4) else 0)
def rt(B,W,K,sd,q,lf,lg):
 global NN,AB
 if len(T)>300000:T.clear()
 mp={}
 for s in lg:mp[pk(B,W,K,sd,s)]=s
 if len(mp)==1:return lg[0]
 NN=0;AB=0;od=list(mp);bs=lg[0]
 for d in range(1,40):
  a=-Z-1;sc={}
  for m in od:
   s=-sr(*mk(B,W,K,sd,q,lf,m),d-1,-Z-1,-a,1)
   if AB:return bs
   sc[m]=s
   if s>a:a=s
  od.sort(key=lambda m:-sc[m]);bs=mp[od[0]]
  if sc[od[0]]>Z-128:break
 return bs
def ps(p):
 f=p.split();B=W=K=0
 for i,c in enumerate(f[0]):
  if c!='.':
   if c<'a':K|=1<<i
   if c in 'bB':B|=1<<i
   else:W|=1<<i
 return B,W,K,f[1]=='w',int(f[2])
def post(p,b):
 r=u.Request(E+p,json.dumps(b).encode(),{"content-type":"application/json"})
 with u.urlopen(r) as x:return json.load(x)
while(g:=post("/game",{}))["status"]!="done":
 while g["status"]=="your_move":
  B,W,K,sd,q=ps(g["position"])
  mv=rt(B,W,K,sd,q,g["max_plies"]-g["plies"],g["legal_moves"])
  try:g=post("/move",{"game":g["game"],"move":mv})
  except Exception:g=post("/move",{"game":g["game"],"move":g["legal_moves"][0]})
