default(parisizemax, 2000000000);
u3 = Mod(1,3);
Tp = u3*T;
q=u3*1; p=u3*0; u=u3*1;
Ns=List(); Ws=List();
\\ check all lemma identities n=0..8
{
for(n=0,8,
  e = (-1)^n;
  N=[q,p;p,u]; listput(Ns,N);
  w = q^2-p^2-e*u3;
  c1 = (w^2 - Tp*p*q^3)==0;
  c2 = (matdet(N) - e*u3)==0;
  c3 = poldegree(lift(q))==(3^n-1)/2;
  c4 = (lift(p)==0) || (poldegree(lift(p))<poldegree(lift(q)));
  c5 = (p^4+p^2*q^2-Tp*p*q^3+q^4 - (-u3 - e*(q^2-p^2)))==0;
  \\ w_{n+1} formula
  Q = Tp*q^3 - p*q^2 - p^3 + e*p; P=q^3; U=p*(q^2-e*u3);
  c6 = (Q - (Tp*q^3 - p*w + p^3))==0;
  c7 = (Q^2 - (Tp^2*q^6+p^6+w^3+p^4*w))==0;
  c8 = (Q^2-P^2+e*u3 - (Tp^2*q^6+p^4*w))==0;
  c9 = (Q+U - (Tp*q^3-p^3))==0;
  print(n," ",[c1,c2,c3,c4,c5,c6,c7,c8,c9], " degq=",poldegree(lift(q)));
  q=Q; p=P; u=U;
);
}
G=[-Tp,u3;u3,0*u3];
cube(M)=matrix(2,2,i,j,M[i,j]^3);
{
for(n=1,7,
  A=Ns[n+2]; B=Ns[n+1]*G*cube(Ns[n])*G*Ns[n+1];
  print("Lemma3 n=",n," ", (A-B)==0*A);
  H=G*cube(Ns[n])*G;
  qq=Ns[n][1,1]; pp=Ns[n][1,2];
  Q=Ns[n+1][1,1]; P=Ns[n+1][1,2]; U=Ns[n+1][2,2]; E=(-1)^n;
  Qp=Ns[n+2][1,1]; Pp=Ns[n+2][1,2]; Up=Ns[n+2][2,2];
  print("  H12=-(Q+U) ",H[1,2]+(Q+U)==0," H21 ",H[2,1]==H[1,2]," H22=P ",H[2,2]-P==0," detH ",matdet(H)-u3*(-E)==0,
   " (*) ",P*Qp-(Q^4+E*Q^2+u3)==0," Pp=Q^3 ",Pp-Q^3==0," Up ",Up-P*(Q^2-E*u3)==0);
  v=[-P;Q]; X=Ns[n+1]*H*Ns[n+1]; Y=Ns[n+2];
  z=[Q;P];
  adjY=[Y[2,2],-Y[1,2];-Y[2,1],Y[1,1]];
  print("  Nv ", Ns[n+1]*v - [0*u3; E*u3]==[0;0]*u3, " Xv=Yv ", (X*v - Y*v)==[0*u3;0*u3], " zadjz=P ", (z~*adjY*z - P)==0);
);
}
\\ Lemma 3 at n=0 would need N_{-1}; test M(Omega_n)=N_n directly
M(w)={my(R=[u3,0*u3;0*u3,u3]); for(i=1,#w, R=R*[w[i],u3;u3,0*u3]); R}
Om=List(); listput(Om,[]); listput(Om,[Tp]);
{
for(n=2,7, a=Om[n]; b=Om[n-1]; listput(Om, concat([a, [-Tp], apply(x->x^3,b), [-Tp], a])));
for(n=0,7, print("M(Omega_",n,")=N_n ", M(Om[n+1])==Ns[n+1], " len ",#Om[n+1]));
}
\\ continued fraction matrix convention: [0;c1..ck]=Pk/Qk
{
cf(w)=my(x=0*u3); forstep(i=#w,1,-1, x = 1/(w[i]+x)); x;
w=Om[4]; R=M(w); print("convention: Pk/Qk = [0;c1..ck] ", R[2,1]/R[1,1]==cf(w), " Pk-1/Qk-1 ", R[2,2]/R[1,2]==cf(w[1..#w-1]));
}
quit
