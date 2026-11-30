default(parisizemax, 2000000000);
a(n)=if(n%2, 0, my(m=n/2); lift(Mod((-1)^m*binomial(4*m+1,m),3)));
\\ Lemmas 1 and 3 with PARI polynomials over F_3
{
 o=Mod(1,3); T='T*o; K=9; q=vector(K+2); p=vector(K+2); u=vector(K+2);
 q[1]=1*o; p[1]=0*o; u[1]=1*o;
 for(i=1,K+1, my(n=i-1,e=(-1)^n);
   p[i+1]=q[i]^3; q[i+1]=T*q[i]^3 - p[i]*q[i]^2 - p[i]^3 + e*p[i]; u[i+1]=p[i]*(q[i]^2-e));
 G=[-T,o;o,0*o]; bad=0;
 for(i=1,K+2, my(n=i-1,e=(-1)^n, w=q[i]^2-p[i]^2-e);
   if(w^2!=T*p[i]*q[i]^3, bad++); if(q[i]*u[i]-p[i]^2!=e*o, bad++);
   if(poldegree(q[i])!=(3^n-1)/2, bad++));
 for(i=2,K+1, my(N=[q[i],p[i];p[i],u[i]], M=[q[i-1]^3,p[i-1]^3;p[i-1]^3,u[i-1]^3], R=N*G*M*G*N);
   if(R!=[q[i+1],p[i+1];p[i+1],u[i+1]], bad++));
 print("PARI: Lemma 1(i),(ii), Lemma 2 deg for n=0..",K+1,"; Lemma 3 for n=1..",K," : failures=",bad);
}
\\ Hankel determinants: mod 3 and over Z (Corollary B), against the C++ values
{
 my(v=readstr("logs/hankel_values.txt")); H=vector(#v, i, my(s=strsplit(v[i]," ")); eval(s[2]));
 bad=0; for(N=1,250, my(d=matdet(matrix(N,N,i,j,Mod(a(i+j-2),3)))); if(d!=Mod(H[N+1],3), bad++));
 print("PARI: H_N mod 3 (incl. value, not only zero/nonzero) N=1..250 vs C++ : mismatches=",bad);
 bad=0; maxd=0; for(N=1,150, my(D=matdet(matrix(N,N,i,j,a(i+j-2)))); if(Mod(D,3)!=Mod(H[N+1],3), bad++); maxd=max(maxd, #digits(abs(D)+1)));
 print("PARI: integer Delta_N (a_n in {0,1,2}) reduced mod 3 vs H_N, N=1..150 : mismatches=",bad," (largest |Delta_N| has ",maxd," digits)");
 print("PARI: Delta_0..Delta_12 = ", vector(13,k, if(k==1,1, matdet(matrix(k-1,k-1,i,j,a(i+j-2))))));
}
\\ continued fraction of the quartic root cross-check by power series
{
 my(M=3000, f=O('x^2), x='x); for(it=1, M\2+2, f=subst(x*(1+y^2+y^4),y,f)*Mod(1,3) + O('x^min(2*it+2,M)));
 bad=0; for(n=0,M-3, if(polcoef(f,n+1)!=Mod(a(n),3), bad++));
 print("PARI: fixed-point iteration of f=x(1+f^2+f^4) vs a_n for n<",M-2," : mismatches=",bad);
}
quit
