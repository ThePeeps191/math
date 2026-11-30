# AAB "Open question": D nonzero of positive degree, D | a1, [a_n,...,a_1] = D^{-1}[a_1,...,a_n]  ==>  n even and a_{n-k} = a_{k+1}/D^{(-1)^k}.
from sympy import symbols, together, cancel, factor, Poly, GF
T=symbols('T')
def cf(l):
    v=l[-1]
    for a in reversed(l[:-1]): v=a+1/v
    return together(v)
D=T**2
a=[T**3, T, T-1, T**3+T+1, T]
diff=cancel(together(cf(a[::-1]) - cf(a)/D))
print("a =",a,"  D =",D)
print("D divides a1:", Poly(a[0],T).rem(Poly(D,T)).is_zero, "| all deg a_i > 0:", all(Poly(x,T).degree()>0 for x in a))
print("[a5..a1] - D^-1 [a1..a5] over Q  =",diff)
print("over F_3 numerator is zero:", Poly(diff.as_numer_denom()[0],T,modulus=3).is_zero)
print("n =",len(a),"is odd; D | a3:", Poly(a[2],T,modulus=3).rem(Poly(D,T,modulus=3)).is_zero)
