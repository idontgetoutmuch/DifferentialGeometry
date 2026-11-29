from math import *
# ---------- 1. sphere holonomy figure in the style of holonomy.tex ----------
N=(0,-0.9); A=(2.3,0.55); B=(-2.3,0.55)
def seg(p,q,n):
    return [(p[0]+(q[0]-p[0])*i/n, p[1]+(q[1]-p[1])*i/n) for i in range(n+1)]
base=seg(N,A,40)+seg(A,B,60)[1:]+seg(B,N,40)[1:]
L=len(base)-1
H=5.1; drift=0.75
def lift(i): x,y=base[i]; return (x, y+H+drift*i/L)
out=[]
o=out.append
o(r"""\documentclass[tikz,border=6pt]{standalone}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[>=Stealth, line cap=round,
  lift/.style={magenta, very thick},
  fibre/.style={black!60, thick},
  plane/.style={teal!70!black, fill=teal!15, fill opacity=0.8},
  vec/.style={blue!70!black, very thick, -{Stealth[length=5pt]}}]""")
o(r"\draw[black!50, fill=black!4] (-3.4,-1.6) -- (2.6,-1.6) -- (3.6,1.4) -- (-2.4,1.4) -- cycle;")
o(r"\node at (3.0,-1.25) {$S^2$};")
o(r"\draw[magenta, very thick, ->] "+" -- ".join("(%.3f,%.3f)"%p for p in base[:-2])+";")
o(r"\fill (%.2f,%.2f) circle (1.6pt) node[below] {$N$};"%N)
o(r"\node[below right] at (%.2f,%.2f) {$E_1$};"%A)
o(r"\node[below left] at (%.2f,%.2f) {$E_2$};"%B)
o(r"\node[magenta] at (-1.9,-1.25) {the walk};")
o(r"\draw[->, thick] (4.9,3.6) -- node[right] {$\pi$} (4.9,1.6);")
idx=[20,40,100,120]
for i in idx:
    x,y=lift(i); o(r"\draw[fibre] (%.3f,%.3f) -- (%.3f,%.3f);"%(x,y-0.9,x,y+0.9))
for i in idx+[0]:
    x,y=lift(i); ay=0.12*sin(2*pi*i/L)
    o(r"\draw[plane] (%.3f,%.3f) -- (%.3f,%.3f) -- (%.3f,%.3f) -- (%.3f,%.3f) -- cycle;"%(x-0.64,y-ay-0.13,x+0.2,y+ay-0.13,x+0.64,y+ay+0.13,x-0.2,y-ay+0.13))
x0,y0=lift(0); x1,y1=lift(L)
o(r"\draw[black!80, very thick] (0,%.2f) -- (0,%.2f);"%(y0-0.9,y1+1.3))
o(r"\node[anchor=south] at (0,%.2f) {$\pi^{-1}(N)\cong SO(2)$};"%(y1+1.3))
o(r"\draw[lift, ->] "+" -- ".join("(%.3f,%.3f)"%lift(i) for i in range(L+1))+";")
o(r"\fill[magenta] (0,%.3f) circle (2pt) node[below left, black] {$q_0$};"%y0)
o(r"\fill[magenta] (0,%.3f) circle (2pt) node[right, black] {$q_1$};"%y1)
for i in idx+[0]:
    x,y=lift(i); rot=90-90*i/L
    o(r"\draw[vec] (%.3f,%.3f) -- ++(%.1f:0.42);"%(x,y+0.32,rot))
o(r"\draw[vec] (0,%.3f) -- ++(0:0.42);"%(y1+0.55))
o(r"\draw[<->, thick, blue!70!black] (-0.55,%.3f) -- (-0.55,%.3f);"%(y0,y1))
o(r"""\node[align=center] at (0.8,%.2f) {\textcolor{magenta}{horizontal lift (parallel transport)}\\
    \textcolor{blue!70!black}{holonomy $=$ a quarter-turn $=$ area enclosed}\\
    \textcolor{teal!70!black}{horizontal spaces of the Levi-Civita connection}};"""%(y1+2.9))
o(r"\end{tikzpicture}\end{document}")
open("sphere-holonomy.tex","w").write("\n".join(out))

# ---------- 2. sphere snapshot strip ----------
a,e=radians(45),radians(22); R=0.85
right=(-sin(a),cos(a),0); up=(-sin(e)*cos(a),-sin(e)*sin(a),cos(e)); view=(cos(e)*cos(a),cos(e)*sin(a),sin(e))
dot=lambda u,v:sum(x*y for x,y in zip(u,v))
def S(th,ph): th,ph=radians(th),radians(ph); return (sin(th)*cos(ph),sin(th)*sin(ph),cos(th))
def eth(th,ph): th,ph=radians(th),radians(ph); return (cos(th)*cos(ph),cos(th)*sin(ph),-sin(th))
frames=[("start",0,0,0),("leg 1",45,0,0),("corner",90,0,0),("leg 2",90,45,0),("corner",90,90,0),("leg 3",45,90,0),("end",0,90,90)]
out=[]; o=out.append
o(r"""\documentclass[tikz,border=6pt]{standalone}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[vec/.style={blue!70!black, very thick, -{Stealth[length=5pt]}}]""")
tri=[S(t,0) for t in range(0,91,5)]+[S(90,p) for p in range(0,91,5)]+[S(t,90) for t in range(90,-1,-5)]
for k,(name,th,ph,vph) in enumerate(frames):
    cx=k*2.3
    P=lambda p:(cx+R*dot(p,right),R*dot(p,up))
    f=lambda p:"(%.3f,%.3f)"%P(p)
    o(r"\draw[black!50, fill=black!3] (%.2f,0) circle (%.2f);"%(cx,R))
    o(r"\draw[orange!70!black] "+" -- ".join(f(p) for p in tri)+" -- cycle;")
    p=S(th,ph)
    if k==len(frames)-1:
        v=eth(0,0); o(r"\draw[blue!25, very thick, -{Stealth[length=5pt]}] %s -- %s;"%(f(p),f(tuple(x+0.6*y for x,y in zip(p,v)))))
        v=eth(0,90)
    else:
        v=eth(th,ph)
    o(r"\fill %s circle (1.4pt);"%f(p))
    o(r"\draw[vec] %s -- %s;"%(f(p),f(tuple(x+0.6*y for x,y in zip(p,v)))))
    o(r"\node[font=\small] at (%.2f,-1.25) {%s};"%(cx,name))
o(r"\node[font=\small, align=center] at (%.2f,-1.9) {the arrow is carried along the walk without turning; at the end (dark) it is a quarter-turn from where it started (pale)};"%(3*2.3))
o(r"\end{tikzpicture}\end{document}")
open("sphere-strip.tex","w").write("\n".join(out))

# ---------- 3. Essen--Nordmark snapshot strip ----------
rin,rout=0.35,1.0
Iin,Iout=rin**2,rout**2
fac=(Iout-Iin)/(Iout+Iin)
Psi=pi/fac
# stages: (label, phi1, phi2, rho1, rho2)
st=[]
p1=p2=pi/2  # legs up: upside down
st.append(("start",p1,p2,rout,rout))
st.append(("tuck front",p1,p2,rin,rout))
for frac,lab in [(0.5,"twisting"),(1.0,"twisted")]:
    d=Psi*frac
    st.append((lab,p1+d*Iout/(Iin+Iout),p2-d*Iin/(Iin+Iout),rin,rout))
q1,q2=p1+Psi*Iout/(Iin+Iout),p2-Psi*Iin/(Iin+Iout)
st.append(("swap legs",q1,q2,rout,rin))
for frac,lab in [(0.5,"untwisting"),(1.0,"untwisted")]:
    d=Psi*frac
    st.append((lab,q1-d*Iin/(Iin+Iout),q2+d*Iout/(Iin+Iout),rout,rin))
r1,r2=q1-Psi*Iin/(Iin+Iout),q2+Psi*Iout/(Iin+Iout)
st.append(("legs out",r1,r2,rout,rout))
out=[]; o=out.append
o(r"""\documentclass[tikz,border=6pt]{standalone}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[leg/.style={line width=2pt, line cap=round}]""")
for k,(lab,a1,a2,ra,rb) in enumerate(st):
    cx=k*2.1
    o(r"\draw[black!25, rounded corners=3pt] (%.2f,-1.25) rectangle (%.2f,1.25);"%(cx-0.98,cx+0.98))
    for dx,ang,rho,col,name in [(-0.45,a1,ra,"orange!80!black","F"),(0.45,a2,rb,"blue!60!black","H")]:
        x=cx+dx
        o(r"\draw[black!60, fill=white] (%.3f,0) circle (0.22);"%x)
        o(r"\draw[leg, %s] (%.3f,0) -- ++(%.2f:%.3f);"%(col,x,degrees(ang),0.22+0.6*rho))
        o(r"\node[font=\scriptsize] at (%.3f,-0.3) {%s};"%(x-0.34,name))
    o(r"\node[font=\small, align=center, anchor=north] at (%.2f,-1.35) {%s};"%(cx,lab))
o(r"""\node[font=\small, align=center] at (%.2f,-2.45) {end-on views, legs marking each half's belly: \textcolor{orange!80!black}{front} and \textcolor{blue!60!black}{hind};
upside down at the start, right way up at the end\\
tucked legs have inertia %.2f of extended ones, so the twist needed for a half-turn is \(%.0f^\circ\)};"""%((len(st)-1)*2.1/2, Iin/Iout, degrees(Psi)))
o(r"\end{tikzpicture}\end{document}")
open("en-strip.tex","w").write("\n".join(out))
print("Psi deg",degrees(Psi), "final",degrees(r1)%360,degrees(r2)%360)
