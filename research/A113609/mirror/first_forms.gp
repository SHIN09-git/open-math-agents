\\ A113609. Exact binary quadratic form computations for the least lower prime.
\\ Run with gp -q first_forms.gp in this directory.
check(ok, message) = if(!ok, print("FAILED ", message); quit(1));
K=11896816755526119775342820652038326727542920;
P=9*K-1;
H=6923184157623555300012;
factors=[2,3,163,3539460203284026227];
check(isprime(P),"P prime");
check(H==4*3*163*3539460203284026227 && vecprod(vector(#factors,i,isprime(factors[i])))==1,"order factorization");
A=19; u=7;
check((u^2+2*P)%A==0,"integral form");
form=Qfb(A,2*u,(u^2+2*P)/A);
principal=Qfb(1,0,2*P);
check((2*u)^2-4*A*((u^2+2*P)/A)==-8*P,"discriminant");
check(qfbpow(form,H)==principal,"H gives the principal form");
print("I^H = ",principal);
for(i=1,#factors, my(e=factors[i],w=qfbpow(form,H/e)); check(w!=principal,"order test"); print("I^(H/",e,") = ",w));
B=sqrtint(8*P\3);
check(3*B^2<=8*P && 8*P<3*(B+1)^2,"reduction bound");
bits=logint(B,2)+1;
check(bits==74 && (bits*B)\H==180,"class index bound");
print("B = ",B,", dyadic intervals = ",bits,", index <= ",(bits*B)\H);
print("Exact form certificate passed.");
quit(0)
