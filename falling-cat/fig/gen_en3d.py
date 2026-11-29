from math import *
# Essen--Nordmark reduced configuration space (alpha, psi, phi), exact plane field
# H = ker(dphi + 1/2 cos(2 alpha) dpsi); loop: twist at alpha=pi/2, swap, untwist at alpha=0, swap back.
Psi=pi
sa=4/(pi/2); sp=4/Psi; sf=4/pi
def X(al,ps,ph): a,p,f=al*sa,ps*sp,ph*sf; return (a+0.9*p, f+0.3*p)
c=lambda al,ps,ph:"(%.3f,%.3f)"%X(al,ps,ph)
out=[];o=out.append
o(r"""\documentclass[tikz,border=6pt]{standalone}
\usepackage{amsmath}
\usetikzlibrary{arrows.meta}
\begin{document}
\begin{tikzpicture}[lab/.style={font=\small},
  plane/.style={teal!70!black, fill=teal!20, fill opacity=0.75, thin},
  lift/.style={magenta, very thick}]""")
# box edges (floor = shape space, phi = 0)
fl=[(0,0),(pi/2,0),(pi/2,Psi),(0,Psi)]
o(r"\draw[black!40, fill=black!4] "+" -- ".join(c(a,p,0) for a,p in fl)+" -- cycle;")
for a,p in fl: o(r"\draw[black!25] %s -- %s;"%(c(a,p,0),c(a,p,pi*1.15)))
# axes labels
o(r"\node[lab, below] at %s {\(\alpha\)};"%c(pi/4,0,0))
o(r"\node[lab, below] at %s {\(0\)};"%c(0,0,0))
o(r"\node[lab, below] at %s {\(\pi/2\)};"%c(pi/2,0,0))
o(r"\node[lab, right] at %s {\(\psi\)};"%c(pi/2,Psi/2,0))
o(r"\node[lab, left] at %s {\(\phi\)};"%c(0,0,pi*0.6))
o(r"\node[lab, black!60] at %s {shape space};"%c(pi/8,Psi*0.5,0))
# shadow of the loop on the floor
o(r"\draw[magenta!50, dashed, thick] "+" -- ".join(c(a,p,0) for a,p in [(pi/2,0),(pi/2,Psi),(0,Psi),(0,0)])+" -- cycle;")
# plane field: grid at height phi = h
def plane(al,ps,ph,ea=0.07*pi,ep=0.09*pi):
    k=-0.5*cos(2*al)
    pts=[(al-ea,ps-ep,ph-k*ep),(al+ea,ps-ep,ph-k*ep),(al+ea,ps+ep,ph+k*ep),(al-ea,ps+ep,ph+k*ep)]
    o(r"\draw[plane] "+" -- ".join(c(*q) for q in pts)+" -- cycle;")
# the lift
L=[]
N=40
for i in range(N+1): ps=Psi*i/N; L.append((pi/2,ps,ps/2))
for i in range(1,N+1): L.append((pi/2-pi/2*i/N,Psi,Psi/2))
for i in range(1,N+1): ps=Psi*(1-i/N); L.append((0,ps,Psi/2+(Psi-ps)/2))
for i in range(1,N+1): L.append((pi/2*i/N,0,Psi))
o(r"\draw[lift, -{Stealth[length=7pt]}] "+" -- ".join(c(*q) for q in L)+";")
for q in [(pi/2,Psi*0.3,Psi*0.15),(pi/2,Psi*0.75,Psi*0.375),(pi*0.3,Psi,Psi/2),(0,Psi*0.8,Psi/2+Psi*0.1),(pi*0.25,0,Psi)]:
    plane(*q)
# fibre over the start, and holonomy
o(r"\draw[black!80, very thick] %s -- %s;"%(c(pi/2,0,-0.15),c(pi/2,0,pi*1.15)))
o(r"\fill[magenta] %s circle (2pt) node[right, black] {\(q_0\)};"%c(pi/2,0,0))
o(r"\fill[magenta] %s circle (2pt) node[right, black] {\(q_1\)};"%c(pi/2,0,pi))
x0,y0=X(pi/2,0,0); x1,y1=X(pi/2,0,pi)
o(r"\draw[<->, thick, blue!70!black] (%.3f,%.3f) -- (%.3f,%.3f) node[midway, right] {\(\pi\)};"%(x0+0.9,y0,x1+0.9,y1))
# stroke labels
o(r"\node[lab, magenta!80!black, right] at %s {1 twist};"%c(pi/2+0.1,Psi*0.5,Psi*0.25))
o(r"\node[lab, magenta!80!black, above] at %s {2 swap};"%c(pi/4,Psi,Psi/2))
o(r"\node[lab, magenta!80!black, below] at %s {3 untwist};"%c(0,Psi*0.4,Psi*0.78))
o(r"\node[lab, magenta!80!black, above left] at %s {4 swap back};"%c(pi/8,0,Psi))
o(r"""\node[font=\footnotesize, align=center] at (4.2,-1.3) {planes: \(H = \ker\big(d\phi + \tfrac12\cos 2\alpha\, d\psi\big)\); level in the \(\alpha\) direction, tilted in the \(\psi\) direction\\
by an amount depending on \(\alpha\). The lift climbs on both twists, is level on the swaps, and ends \(\pi\) above where it began.};""")
o(r"\end{tikzpicture}\end{document}")
open("en-3d.tex","w").write("\n".join(out))
