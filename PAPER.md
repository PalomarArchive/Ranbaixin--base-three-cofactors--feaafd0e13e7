# A cofactor bound for a cubic congruence in base three

Ranbaixin

[Marco Ripà's question](https://mathoverflow.net/questions/516909) asks for restrictions on primes \(p\ge5\) satisfying
\[
3^{p-1}\equiv1\pmod{p^3}. \tag{1}
\]
We give an elementary restriction for orders \(d=\operatorname{ord}_p(3)=6e\), where \(e>1\) is odd. When \(e=3^k\) with \(k\ge2\), the bound is
\[
(3d+1)p^3\le 3^e+3^{(e+1)/2}+1. \tag{2}
\]
The factor \(3d+1\) comes from a congruence on the entire cofactor. It may still contain \(p\). The existence of a prime satisfying (1) remains open here.

## 1. A gap above one

Write \(e=2m+1\), \(x=3^m\) with \(m\ge1\), and take either \(r=x-1\) or \(r=x+1\). Set
\[
A_r=3xr+1=3^e\pm3^{(e+1)/2}+1.
\]

**Lemma 1.** Neither value of \(A_r\) is a cube.

**Proof.** If \(A_r=y^3\), then \(y>1\) and \(y\equiv1\pmod3\). Write \(y=3u+1\). Since
\[
y^3-1=3(y-1)(3u^2+3u+1),
\]
we have \(x\mid y-1\). Now \(y\ge x+1\), yet
\[
A_r\le3x(x+1)+1=(x+1)^3-x^3<(x+1)^3.
\]
This proves the claim. The two expressions are differences of consecutive cubes, so the exponent-three case of Fermat's last theorem also suffices. The local proof uses only divisibility at 3. □

**Lemma 2.** Let \(p\ge1\) be any integer. Assume \(A_r=p^3z\), \(3\mid c\), \(c\mid p-1\) and \(c\mid xr\), with \(c>0\). Then
\[
z\equiv1\pmod{3c},\qquad z\ge 3c+1.
\]

**Proof.** We have \(3c\mid A_r-1\). The identity \(p^3-1=(p-1)(p^2+p+1)\) gives \(3c\mid p^3-1\). Thus \(z\equiv1\pmod{3c}\), and Lemma 1 excludes \(z=1\). □

## 2. Selecting a factor

**Theorem 3.** Suppose \(p\) is prime and satisfies (1), with exact order \(d=6(2m+1)\), \(m\ge1\). For every \(1\le j\le m\) with \(2\cdot3^j\mid p-1\), one of the two factors has the form
\[
A_r=p^3z,\qquad z\equiv1\pmod{6\cdot3^j},\qquad z\ge6\cdot3^j+1.
\]

**Proof.** By Fermat's theorem \(d\mid p-1\). Put \(h=(p-1)/d\). The geometric quotient of \(3^{p-1}-1\) by \(3^d-1\) is congruent to \(h\) modulo \(p\), where \(0<h<p\). Consequently \(p^3\mid3^d-1\). Use
\[
3^{6e}-1=(3^{3e}-1)(3^e+1)A_{x-1}A_{x+1}.
\]
The first two factors would force orders dividing \(3e\) or \(2e\). The last two differ by \(6x\), which is coprime to \(p\). Thus exactly one absorbs \(p^3\). Since \(r\) is even and \(3^j\mid x\), Lemma 2 applies with \(c=2\cdot3^j\). □

**Corollary 4.** If \(e=3^k\) with \(k\ge2\), then (2) holds.

**Proof.** Induction gives \(2(k+1)+1\le3^k\). Thus \(j=k+1\) is allowed in Theorem 3, since \(2\cdot3^{k+1}=d\). Bound the selected factor by the larger one. □

## 3. Scope

The factors in Theorem 3 multiply to \(\Phi_6(3^e)\). For \(e=3^k\), the identity \(\Phi_6(X^{3^k})=\Phi_{6\cdot3^k}(X)\) identifies this with the cyclotomic value at exact order \(d\). Both factors are coprime to \(d\). In this case every prime dividing either factor has order \(d\), giving the weaker estimate \(z\ge d+1\) directly from Lemma 1. The extra multiplier of three in (2) follows even when \(z\) has several prime factors.

For a general odd \(e\), smaller orders may occur. At \(e=7\), for example, the smaller full factor is \(2107=7\cdot301\). Removing the lower layer gives 301. Removing its common factor with 42 gives 43. Lemma 1 concerns 2107. It says nothing by itself about the cubeness of either quotient. The comparison theorems are the four statements in Sections 1 and 2, with the standard divisibility \(d\mid p-1\) an explicit Lean hypothesis. The cyclotomic interpretation in this section is explanatory.

Pace Nielsen's [answer about hyper-Wieferich primes](https://mathoverflow.net/questions/406297) considers an entire geometric quotient constrained to be a power of a single prime. In (1) other prime factors are unrestricted. S. Pineda Montoya's [Proposition 8.1](https://hexagonmath.org/pdf/2612.02751v1#page=36) concerns primitive parts at orders \(2^i r^b\) with \(r\ge7\) prime. The order in (2) has odd prime divisor 3. These comparisons give context. We make no claim of priority.
