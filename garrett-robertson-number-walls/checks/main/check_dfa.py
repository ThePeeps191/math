# Independent check of the 7-state LSD-first DFAO against a_n computed from the equation f = x(1+f^2+f^4)
import numpy as np, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
trans={0:(1,2,0),1:(1,3,4),2:(2,2,2),3:(2,1,2),4:(5,2,4),5:(5,6,0),6:(2,5,2)}
out=[1,1,0,0,2,2,0]
def run(n):
    s=0
    while n: s=trans[s][n%3]; n//=3
    return out[s]
from math import comb
def lucas(a,b):
    r=1
    while a or b:
        x,y=a%3,b%3
        if y>x: return 0
        r=r*comb(x,y)%3; a//=3; b//=3
    return r
def a(n): 
    if n%2: return 0
    m=n//2; return (lucas(4*m+1,m)*(-1)**m)%3
N=3**13
bad=[n for n in range(N) if run(n)!=a(n)]
print("checked n <",N,"mismatches:",len(bad), bad[:5])
# leading zeros must not change the output (state reached after extra 0 digits has same output)
print("leading-zero invariance:", all(out[trans[s][0]]==out[s] for s in range(7)))
