from math import *
a,e=radians(45),radians(22); R=2.2
right=(-sin(a),cos(a),0); up=(-sin(e)*cos(a),-sin(e)*sin(a),cos(e)); view=(cos(e)*cos(a),cos(e)*sin(a),sin(e))
dot=lambda u,v:sum(x*y for x,y in zip(u,v))
def P(p): return (R*dot(p,right),R*dot(p,up))
def S(th,ph): th,ph=radians(th),radians(ph); return (sin(th)*cos(ph),sin(th)*sin(ph),cos(th))
def eth(th,ph): th,ph=radians(th),radians(ph); return (cos(th)*cos(ph),cos(th)*sin(ph),-sin(th))
f=lambda p:"(%.3f,%.3f)"%P(p)
L=[]
L.append(r"\documentclass[tikz,border=6pt]{standalone}")
L.append(r"\usetikzlibrary{arrows.meta}")
L.append(r"\begin{document}\begin{tikzpicture}[vec/.style={blue!70!black, very thick, -{Stealth[length=6pt]}}, lab/.style={font=\small}]")
L.append(r"\shade[ball color=black!4] (0,0) circle (%.3f);"%R)
L.append(r"\draw[black!60] (0,0) circle (%.3f);"%R)
# equator front/back
front=[S(90,p) for p in range(0,361,3)]
seg=[];segs=[]
for p in range(0,361,3):
    q=S(90,p); vis=dot(q,view)>0
    segs.append((vis,f(q)))
cur=None;buf=[]
def flush():
    if len(buf)>1: L.append((r"\draw[black!55] " if cur else r"\draw[black!30,dashed] ")+" -- ".join(buf)+";")
for vis,c in segs:
    if cur is None or vis==cur: buf.append(c); cur=vis
    else:
        buf.append(c); flush(); buf[:]=[c]; cur=vis
flush()
# octant triangle fill
tri=[S(t,0) for t in range(0,91,3)]+[S(90,p) for p in range(0,91,3)]+[S(t,90) for t in range(90,-1,-3)]
L.append(r"\fill[orange!35, fill opacity=0.8] "+" -- ".join(f(p) for p in tri)+" -- cycle;")
L.append(r"\draw[orange!70!black, thick] "+" -- ".join(f(p) for p in tri)+" -- cycle;")
# vectors along path
for th in [0,30,60,90]:
    p=S(th,0); v=eth(th,0); L.append(r"\draw[vec] %s -- %s;"%(f(p),f(tuple(x+0.32*y for x,y in zip(p,v)))))
for ph in [30,60]:
    p=S(90,ph); v=eth(90,ph); L.append(r"\draw[vec] %s -- %s;"%(f(p),f(tuple(x+0.32*y for x,y in zip(p,v)))))
for th in [90,60,30]:
    p=S(th,90); v=eth(th,90); L.append(r"\draw[vec] %s -- %s;"%(f(p),f(tuple(x+0.32*y for x,y in zip(p,v)))))
# final vector at pole in magenta
p=S(0,0); L.append(r"\draw[magenta!80!black, very thick, -{Stealth[length=6pt]}] %s -- %s;"%(f(p),f(tuple(x+0.32*y for x,y in zip(p,eth(0,90)))))) 
L.append(r"\fill %s circle (1.5pt);"%f(S(0,0)))
L.append(r"\node[lab, above] at %s {N};"%f(S(0,0)))
# path direction arrows
L.append(r"\node[lab, orange!50!black, left] at %s {1};"%f(S(45,0)))
L.append(r"\node[lab, orange!50!black, below] at %s {2};"%f(S(92,45)))
L.append(r"\node[lab, orange!50!black, right] at %s {3};"%f(S(45,90)))
x0,y0=P(S(0,0))
L.append(r"\node[lab, align=left, anchor=west] at (%.2f,%.2f) {\textcolor{blue!70!black}{start}: along the first meridian\\\textcolor{magenta!80!black}{end}: along the second meridian\\turned through \(\pi/2\) = area of the triangle};"%(R*0.95,R*1.05))
L.append(r"\node[lab, align=center] at (0,%.2f) {walk 1: pole to equator; 2: a quarter of the equator; 3: back to the pole\\the arrow is carried parallel, never turned};"%(-R-0.55))
L.append(r"\end{tikzpicture}\end{document}")
open("sphere-walk.tex","w").write("\n".join(L))
