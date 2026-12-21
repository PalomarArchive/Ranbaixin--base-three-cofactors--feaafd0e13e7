# A valuation obstruction for a cubic congruence in base three

Ranbaixin

Let \(p\ge5\) be prime with
\[
3^{p-1}\equiv1\pmod{p^3},\qquad d=\operatorname{ord}_p(3).
\]
For every odd \(e\ge9\) we obtain the implication
\[
\boxed{d=6e\quad\Longrightarrow\quad 6v_3(p-1)<e.}
\]
Thus one can discard the entire class \(1\pmod{3^{\lceil e/6\rceil}}\) at these orders. The proof comes from an integer divisibility obstruction with variable step and uses no perfect-power theorem. The existence question of [Marco Ripà](https://mathoverflow.net/questions/516909) remains open here.

## 1. Two carries in an integer product

**Theorem 1.** Let \(W,H,t\) be positive integers with \(3W\mid H\), \(H\ge4\), \(t\ge2\). Set \(x=WH^2\) and take either \(r=x-1\) or \(r=x+1\). Then
\[
(1+tH)^3\nmid 3xr+1.
\]

**Proof.** Write \(H=3K\), so \(W\mid K\) and \(W\le K\). Suppose
\[
A=3xr+1=P^3 z,\qquad P=1+tH.
\]
Since \(P^3\equiv A\equiv1\pmod{3H}\), write \(z=1+3Hu\) with \(u\ge0\). Expanding the product and dividing by \(3H\) gives
\[
WHr=P^3u+t+Ht^2+HKt^3.
\]
Consequently \(u+t=HL\) with \(L\) a positive integer. Substitution gives
\[
P^3L=Wr+2t^2+8Kt^3+H^2t^4. \tag{1}
\]

We claim that
\[
3t^3 L<2W. \tag{2}
\]
Indeed \(A\le(3H+1)W^2H^3<H^6\). The first inequality follows from \(3WH^2+1\le W^2H^3\), since \(WH\ge4\). The second uses \(3H+1<4H\) and \(4W^2<H^2\). Thus \(t<H\), so \(u=HL-t\ge1\). Now \(z\ge3H+1\) gives \(t^3\le W^2\), in particular \(3t\le3W\le H\). Therefore
\[
z=1+3LH^2-3tH\ge 2LH^2.
\]
It follows that \(2t^3 LH^5 < A<4W^2H^4\). Using \(3W\le H\) proves (2).

Equation (1) modulo \(W\) gives \(L\equiv 2t^2\pmod W\). Both positive quantities are less than \(W\) by (2) and \(t\ge2\). This forces the exact equality \(L=2t^2\). Substitution again gives
\[
Wr=10Kt^3+H^2(5t^4+2Ht^5).
\]
But \(Wr\equiv\pm W\pmod{H^2}\), while
\[
W<10Kt^3<H^2-W.
\]
Indeed \(10Kt^3+W<(20/3)K^2+K\le(23/3)K^2<9K^2\). This contradiction proves the theorem. □

## 2. The two signed factors and the exact order

**Theorem 2.** Let \(e=2m+1\), \(m\ge4\), and \(p>1\) be an odd integer. If
\[
p^3\mid A_\pm=3^e\pm3^{(e+1)/2}+1
\]
for either sign, then \(6j<e\) for every nonnegative integer \(j\) such that \(3^j\mid p-1\).

**Proof.** Put \(b=\lfloor m/3\rfloor+1=\lceil e/6\rceil\). Then \(2b\le m\) and \(m-2b+1\le b\). Thus \(H=3^b\), \(W=3^{m-2b}\) satisfy Theorem 1, with \(x=3^m\). If \(6j\ge e\) then \(p=1+tH\) with \(t\) positive and even. But \(A_\pm=3x(x\pm1)+1\), which contradicts Theorem 1. □

**Theorem 3.** Let \(p\) be prime with \(3^{p-1}\equiv1\pmod{p^3}\). Assume \(d=6e\) is the exact order of 3 modulo \(p\), \(d\mid p-1\), and \(e=2m+1\) with \(m\ge4\). Then \(6j<e\) whenever \(3^j\mid p-1\).

**Proof.** The divisibility \(d\mid p-1\) follows from Fermat's theorem and is explicit in the formal statement. Write \(p-1=dh\). The geometric quotient of \(3^{p-1}-1\) by \(3^d-1\) is congruent to \(h\) modulo \(p\), with \(0<h<p\). Hence \(p^3\mid 3^d-1\). Use the standard identity
\[
3^{6e}-1=(3^{3e}-1)(3^e+1)A_- A_+.
\]
Exact order excludes divisibility by \(p\) of the first two factors, and \(p\ge7\) cannot divide the difference \(6\cdot3^m\) of the last two. Thus one signed factor absorbs \(p^3\). Apply Theorem 2. □

## 3. Quantitative comparison and scope

The [earlier cofactor estimate](https://github.com/Ranbaixin/base-three-cofactors/tree/cec26e65b951ad8ac14eabdedc84bd8995593340) gives, for \(1\le j\le m\), \(2\cdot3^j\mid p-1\),
\[
(6\cdot3^j+1)p^3\le A_+.
\]
Since \(p\ge 2\cdot3^j+1\), this size test alone gives \(4j<e\). Theorem 3 replaces 4 by 6, uniformly for odd \(e\ge9\). In terms of order it gives \(d>36v_3(p-1)\).

To measure the difference before primality and order testing, take \(e=3^k\), \(k\ge3\), \(b=\lceil e/6\rceil\), \(H=3^b\). Then \(6e\mid2H\). Count integers \(p=1+2Ha\) with \(a\ge1\), \(3\nmid a\) that pass the earlier size test at their exact valuation \(b\). If \(N\) is the largest index satisfying
\[
(6H+1)(1+2HN)^3\le A_+,
\]
the count is \(N-\lfloor N/3\rfloor\). Since \(e=6b-3\), this count grows on the scale \(H^{2/3}\). Theorem 3 eliminates the entire list from consideration for the stated congruence and order. Indeed, each integer on the list has valuation b, and 6b exceeds e. For the scale estimate, taking cube roots in the displayed inequality gives N of order H^(2/3), since 3^e = H^6/27.

| \(e\) | \(b\) | \(N\) | Integers passing the previous tests above |
|---|---|---|---|
| 27 | 5 | 3 | 2 |
| 81 | 14 | 2,603 | 1,736 |
| 243 | 41 | 1,008,740,122,462 | 672,493,414,975 |

These are counts of integers after two preliminary tests, divisibility of \(p-1\) by \(6e\) and the size inequality. They give no estimate of the number of primes of exact order \(6e\), or of the running time of other methods. In particular the result leaves all smaller valuations open except where another obstruction applies. The table and asymptotic comparison are elementary consequences outside the three formal targets.

The earlier proof used noncubeness of the two full factors. Only the elementary lifting, descent and order-selection steps are reused here. [Nielsen's discussion](https://mathoverflow.net/questions/406297) treats a prime-power condition on an entire geometric quotient. Theorem 1 allows arbitrary further factors in the quotient. No claim of priority is made.
