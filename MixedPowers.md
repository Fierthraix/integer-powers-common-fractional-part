# Equal fractional parts of integer powers

**A classification for [Vejalla's question](https://math.stackexchange.com/questions/4737448/real-number-x-such-that-xn-is-constant-for-all-n-in-s)**

This also addresses [Western Number Theory 2023, problem 023:16, p. 7](https://westcoastnumbertheory.org/wp-content/uploads/2024/12/problem-session-2023.pdf#page=7). All four examples occur in the question, Myerson's answer and Košinár's comment. The result here is an exhaustion argument. Priority has not been established.

## Result

A set $S$ of nonzero integers admits a real $x$ for which all $x^i$ with $i\in S$ have a common nonzero fractional part exactly in the following cases.

* $S$ has at most two elements.
* $S$ is a nonzero integer multiple of one of the four triples in the table.

| Triple | All real bases for the displayed primitive triple |
|---|---|
| {−1, 1, 2} | φ and −1/φ |
| {−4, 1, 3} | θ |
| {−9, 4, 5} | θ |
| {−5, 2, 3} | ρ |

Here φ, θ, ρ are the unique roots greater than 1 of $Y^2-Y-1$, $Y^3-Y-1$, $Y^3-Y^2-1$ respectively. For multiplier $d$ the bases are precisely the real solutions of $x^d$ equal to the corresponding listed base. There is always a positive one. Nonzero fractional parts exclude $x=0,1,-1$ when $S$ is nonempty. The empty set works vacuously.

## Reduction

For a singleton take a positive base whose indicated power is 3/2. For two positive exponents $m<n$, take $x>1$ with $x^n-x^m=1$ by continuity between 1 and 2. If $x^m$ were an integer $N$, then $N>1$ and $N^n=(N+1)^m$, impossible modulo $N$. Invert the base for a pair of negative exponents. For $-\ell,m$ with $\ell,m>0$ take $x>1$ with $x^m-x^{-\ell}=1$ by continuity. Then $0<x^{-\ell}<1$.

Three exponents of the same sign are excluded by the [three-power theorem](ThreePowers.lean), applied to the reciprocal if necessary. For mixed triples negate all three exponents and invert the base if necessary. Divide by their positive gcd and raise the base to that gcd. Now the exponents are $-\ell,m,n$ with $\ell>0$, $0<m<n$ and $\gcd(\ell,m,n)=1$. Put
$$
A=x^m-x^{-\ell},\qquad B=x^n-x^{-\ell}.
$$
These are distinct nonzero integers since $|x|$ is positive and different from 1. The monic polynomial $X^{m+\ell}-AX^\ell-1$ shows that $x$ is an algebraic unit. Its degree is at least two since the only rational algebraic units are ±1.

## Why the degree is at most three

For any conjugate $z$ put $R=|z|^2$, $t=2\Re(z^{-\ell})$ and $G_k(R)=R^k-R^{-\ell}$. Taking squared absolute values gives
$$
G_m(R)=A(A+t),\qquad G_n(R)=B(B+t).
$$
No conjugate has modulus 1, as this would require $A=B=-t$. The product of the conjugate moduli is 1, so some are greater than 1 and some smaller. Eliminating $t$ gives
$$
\frac{R^{n+\ell}-1}{R^{m+\ell}-1}=\frac BA+\frac{B(B-A)}{G_m(R)}. \tag{1}
$$

In particular $B(B-A)>0$. Use any $R>1$ from the conjugates. The left side is greater than 1 and $G_m(R)>0$. If the product were nonpositive then $B/A>1$, forcing $B(B-A)=A^2(B/A)(B/A-1)>0$.

The left side of (1) is strictly increasing separately on $(0,1)$ and $(1,\infty)$. Write it as a product of factors $H_j(R)=(R^{j+1}-1)/(R^j-1)$ for $m+\ell\le j<n+\ell$. Each is greater than 1 on either interval. Start with $H_1=1+R$ and use $H_{j+1}=1+R(1-1/H_j)$. The right side of (1) is strictly decreasing on each interval since $G_m$ increases strictly and has constant nonzero sign there. Consequently all conjugates inside the unit circle have one modulus, and all outside it have one modulus.

For a fixed modulus, $t$ is fixed. Thus $z^{-\ell}$ has fixed modulus and real part, leaving at most a complex conjugate pair of possibilities. Its value determines $z^m,z^n$ and so determines $z$ uniquely. Indeed the quotient of two such conjugates has $\ell$th, $m$th and $n$th powers 1, hence equals 1 by Bézout. In the modulus class containing $x$ there is just one possibility since $x^{-\ell}$ is real. The opposite class has at most two elements. Separability gives degree 2 or 3. In degree 3 the two other roots must be nonreal and complex conjugates.

## A short list of units

There is a conjugate $z$ with $|z|<1$. Thus the nonzero integer $B-A=z^n-z^m$ has absolute value less than 2 and hence exactly 1. This works even if that conjugate is $x$ itself.

* If $|x|>1$, the powers $x^m,x^n$ must have the same sign. Set $y=|x|$ and $k=m$.
* If $0<|x|<1$, those powers must have opposite signs. In particular $x<0$. Set $y=1/|x|$ and $k=n-m$.

In both cases
$$
y^k(y^{n-k}-1)=1,\qquad 1\le k<n.
$$
Therefore $1<y\le\varphi$ since $y(y-1)\le1$. The unit $y$ has the same degree as $x$, and all its other conjugates have modulus less than 1.

In degree two the integral trace is $y\pm1/y$. The plus sign gives a number strictly between 2 and 3. The minus sign gives a number in $(0,1]$, forcing $y=\varphi$.

In degree three the two other roots are a nonreal conjugate pair of modulus $1/\sqrt y$, since their product with $y$ is positive and equals 1. Write the monic minimal polynomial as $Y^3-pY^2+qY-1$. Its integral trace satisfies $-1<p<4$, by bounding the pair's sum by $2/\sqrt y$. We have $y<\varphi$ by degree. Hence
$$
p\varphi-2<q=py-y^2+1/y<p.
$$
Indeed the function on the right decreases strictly from $p$ at 1 to $p\varphi-2$ at φ, because $2y+1/y^2-3=(y-1)^2(2y+1)/y^2>0$. For $p=0,1,2,3$ the only integer possibilities are $(p,q)=(0,-1),(1,0)$. They give $\theta,\rho$ respectively.

As a separate check, the minimal polynomial divides $Y^n-Y^k-1$ in the integer polynomial ring. In degree three its value at 1 is negative, since there is only one real root and that root exceeds 1. Consequently it is −1, giving $q=p-1$. Its value at −1 is negative as well and divides either 1 or 3 up to sign. Thus $-1-2p$ is −1 or −3. This recovers the two cubics without the trace inequalities.

## The four exponent pairs

For $d=n-k>0$, the expression $y^k(y^d-1)$ is strictly increasing in each of $y,k,d$ in the indicated domain. We have $\theta<\rho,\varphi$ by substitution into $Y^3-Y-1$, which increases on $Y>1$. Since $\theta(\theta^2-1)=1$, the case $d\ge2$ forces exactly $y=\theta,k=1,d=2$. For $d=1$ use
$$
\varphi(\varphi-1)=1,\qquad
\theta^4(\theta-1)=1,\qquad
\rho^2(\rho-1)=1.
$$
Thus the possible $(y,k,n)$ are precisely $(\varphi,1,2)$, $(\theta,1,3)$, $(\theta,4,5)$ and $(\rho,2,3)$.

For $x>1$ we must have $x^{-\ell}$ equal to the fractional part of $x^m$. Direct substitution in the quadratic or cubic identities gives
$$
\varphi^{-1}=\varphi-1,\qquad \theta^{-4}=\theta-1,\qquad
\theta^{-9}=\theta^4-3,\qquad \rho^{-5}=\rho^2-2.
$$
Each left side is strictly between 0 and 1. The power drops strictly with $\ell$, so these identities both verify the four examples and force their negative exponents.

For $x<-1$ the equal parity of $m,n$ leaves only $x=-\theta$, $(m,n)=(1,3)$. Odd $\ell$ would force $\theta-\theta^{-\ell}=1$ since this positive difference is less than 2, giving the even exponent 4. Even $\ell$ would require an integer strictly between 1 and 2 since
$$
1<\theta+\theta^{-\ell}\le\theta+\theta^{-2}=2-(\theta-1)^2<2.
$$

For $0<|x|<1$ the difference $k=n-m$ must be odd. This leaves only $-1/\varphi$ with $(m,n)=(1,2)$ and $-1/\theta$ with $(m,n)=(2,3)$. In the first case apply quadratic conjugation to the two integral differences. The conjugate is $\varphi$, forcing $\ell=1$. Conversely conjugation gives integral differences at $-1/\varphi$ as well and this base is nonintegral. In the second case integrality would require
$$
(-\theta)^\ell-\theta^{-2}=(-\theta)^\ell-(1+\theta-\theta^2)\in\mathbb Z.
$$
Every positive power of $\theta$ has nonnegative integral coordinates in the basis $1,\theta,\theta^2$, by $\theta^3=\theta+1$. For even $\ell$ the displayed difference has strictly positive quadratic coordinate. For odd $\ell$ it has strictly negative linear coordinate. Neither is integral.

This exhausts mixed triples. A set of four or more elements must contain three exponents of one sign or two of each sign. In the latter case fix the positive pair. The four allowed ratios $n/m=2,3,5/4,3/2$ are distinct, so the pair uniquely determines the primitive pattern and the scaling factor, and thus determines the single possible negative exponent. This excludes four and finishes the classification.

## Independent arithmetic check

The direct proof above needs no search. [signed.py](signed.py) verifies a second bounded calculation using the quadratic and cubic relations, with exact integer coordinates. Here are the bounds.

Each of the three numbers $y$ exceeds $33/25$ by evaluating the defining polynomials there. An inside conjugate $w$ of $y$ satisfies $|w|\le1/\sqrt y$ and $w^n-w^k=1$. Thus $1<2|w|^k$, hence $y^k<4$ and $y^n<5$. Since $(33/25)^6>5$, one has $n\le5$.

For $|x|>1$, $|A|<y^m+1<5$. At an inside conjugate $z$ of $x$, $|z|^{-\ell}\le |z|^m+|A|<6$, so $y^\ell<36$. For $|x|<1$ the conjugate of $x$ corresponding to $w$ has modulus $1/|w|\le y$ by the unit norm in degrees two and three. Therefore $|A|<y^m+1<6$ and $y^\ell<7$ at the real base. In either case $\ell\le12$ since $(33/25)^{13}>36$. This proves coverage of the small search. The further scan through absolute exponent 100 in the [log](signed.log) is just a consistency check.

The independent checks also reconstructed the four exponent pairs by monotonicity, used both trace and integer-polynomial divisibility to classify the cubics and checked the negative reciprocal branch using nonnegative coordinates. The mixed-sign classification now has a full Lean proof, using a different coefficient argument and inverse branches. See the [status report](README.md).


