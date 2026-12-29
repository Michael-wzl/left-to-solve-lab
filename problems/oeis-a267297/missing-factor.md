# The missing factor in a Pell period

December 29, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Combined orders on the board, #3336885](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3335894)

**The simultaneous assertion remains open.** Suppose both half powers pass. Must $r_n/s_n=n$ at one of the two indices? We obtain a sufficient condition from the missing factor $M=e/T$. We start at 3 because it is the only prime that can occur in both missing factors.

* If 3 is absent from $M$, we split the modulus as $Q=AB$. A small ratio and a period near the old lower bound would require $A$ very close to $Q^{1/3}$ on a logarithmic scale. In particular if $A=1$ the exponent in the bound on $7^s$ increases from just over 1 to $5/4$, up to a constant.
* If 3 divides $M$, then **every** representation $X^2+6Y^2=Q^2$ has $21\mid Y$. There is a converse under an explicit restriction on the prime factors. [The cubic reciprocity calculation](missing-cubic.md) also predicts a signed residue modulo 21 involving $M$ itself.
* The [computations](#computations) include local examples of both behaviours, a ratio test valid on partial divisors and nine additional exclusions. No example of two full half-power passes is known to us.

## Setup

Let $k\ge7$ be odd with $p=2k-1$ and $q=2k+1$ prime. Use either $n=p,q$. Put
$$
 \theta^2=2,\quad \alpha=1+\theta,\quad \alpha^n=A_n+P_n\theta,\quad
 Q=P_n,\quad \epsilon=(2/n),\quad e=(Q-\epsilon)/(2n).
$$
Use the coefficient ring modulo $Q$ with $\bar\theta=-\theta$. Write
$$
 \gamma=3+\theta,\quad w=\gamma/\bar\gamma=(11+6\theta)/7,\qquad
 \delta=\alpha/\bar\alpha=-3-2\theta.
$$
The sign in each definition is global.
$$
 r=\min\{a>0:w^a=\pm\delta^j\text{ for some }j\},\quad
 s=\min\{a>0:w^{na}=\pm1\},\quad T=\operatorname{ord}_Q(w^n).
$$
We have $r/s\in\{1,n\}$, $T/s\in\{1,2\}$ and $\delta$ has order $n$ at every prime divisor. The half power at this side is
$$
 \mathrm{(H)}\qquad w^{ne}=1 \quad\Longleftrightarrow\quad M=e/T\in\mathbb Z .
$$
The [rank calculation](rank-obstruction.md#the-factors-2-and-3) gives $3\parallel e$ on both sides, and the [two exponents have gcd 3](lift-returns.md#the-common-divisor-is-at-most-three). Thus under both half powers
$$
 \gcd(T_p,T_q)=\gcd(s_p,s_q)=
 \begin{cases}3&3\nmid M_p M_q,\\1&3\mid M_p M_q.\end{cases}
$$

## Locating the factor of 3

Put $d=ne/3$ and $F=w^d$. Under (H) we have $F^3=1$. At a prime power $z^f\parallel Q$, the element $F$ is either 1 or satisfies $F^2+F+1=0$. Indeed modulo $z$ the norm-one group is cyclic, and the identity cannot be congruent to a nonidentity cube root since $z\ne3$. At the identity the second polynomial is a unit, and at either primitive root $F-1$ is a unit (also in the split ring, where the two coordinates are inverse). This gives the same alternatives modulo $z^f$.

Let $A$ be the product of the full prime powers where $F=1$, and $B$ the product of all the others. Thus $Q=AB$ with $\gcd(A,B)=1$. Since $F=(w^n)^{e/3}$,
$$
 \boxed{3\mid M\ \Longleftrightarrow\ A=Q,\qquad
 3\nmid M\ \Longleftrightarrow\ 3\mid s\ \Longleftrightarrow\ B>1.} \tag{1}
$$
In particular $B$ identifies exactly the prime powers supplying the factor of 3 in $T$. One can compute $A,B$ without factoring $Q$ or finding $T$.

Here is a second way to locate these factors. For $z\mid Q$ prime let $\sigma=(2/z)$ and $S=z-\sigma$. If $3\mid S$, write $x^2+6y^2=cz$ with $c=1$ for $\sigma=1$ and $c=2$ for $\sigma=-1$. The [proof and examples](missing-cubic.md) show that $3\mid y$ and give the following rules under (H).

| Condition | Consequence |
|---|---|
| $3\nmid S$ | $z^f\mid A$ |
| $3\parallel S$ | $z^f\mid A$ exactly when $7\mid xy$ |
| $9\mid S$ | $7\mid xy$ is necessary. Both parts are possible locally even then. |

In particular, a representation $X^2+6Y^2=Q^2$ with $7\nmid Y$ forces $3\nmid M$ under (H). When $9\nmid S$ at every factor, this condition is also necessary.

## A bound using three powers

**Theorem 1.** Suppose (H) holds and $3\nmid M$. Put $R=\max(A,\sqrt{B/3})$. Then
$$
 \boxed{\quad r=s\ \Longrightarrow\quad 8\cdot 7^{2s}>Q R^3 .\quad} \tag{2}
$$
Consequently, with $\lambda=T/s$, the larger ratio is forced whenever
$$
 M\ \ge\ \frac{2e\log 7}{\lambda\log(QR^3/8)} .
$$
Using $\lambda=1$ suffices if the sign is unknown. In the case $\gcd(T_p,T_q)=3$ the bound applies at **both** indices. It still applies at either individual index with $3\nmid M$ if the gcd is 1.

**Proof.** Write $s=3t$, $\tau=w^{ns}=\pm1$, $a=e/s=\lambda M$. Then $3\nmid na$, and $\tau^a=1$. Suppose $r=s$. We have $w^s=\tau\delta^{3h}$ for some integer $h$ since raising to $n$ fixes the sign and $3$ is invertible modulo $n$. Hence
$$
 G=\tau w^t\delta^{-h},\qquad G^3=1,\qquad G^{na}=F .
$$
Thus $G$ and $G^2$ have the very same identity and primitive parts as $F$.

For $j=1,2,3$ and any $l\equiv jh\bmod n$, take the algebraic integer
$$
 X+Y\theta=\gamma^{jt}\alpha^{-l},\qquad
 H_j(l)=7^{jt/2}\exp\big|jt\log(\gamma/\sqrt7)-l\log\alpha\big|.
$$
Here $\theta=\sqrt2$ in the real embedding and $H_j(l)$ is the larger absolute embedding. Both coordinates are nonzero. Evaluating at $\theta=-3\bmod7$ gives zero, whereas at $\theta=3\bmod7$ the product is nonzero. This is impossible for an integer with just one nonzero coordinate. The ratio to its conjugate is $\tau^jG^j$, and the norm is a unit modulo $Q$.

At $j=1,2$, the modulus $A$ divides $Y$ for positive sign and $X$ for negative sign. At $B$, $G^j$ has trace $-1$. Since the ratio has trace $2(X^2+2Y^2)/(X^2-2Y^2)$, we get
$$
 B\mid\begin{cases}3X^2+2Y^2&\tau^j=1,\\X^2+6Y^2&\tau^j=-1.\end{cases}
$$
Both forms are positive and at most $3H_j(l)^2$ since $X^2+2Y^2$ is the mean square of the two embeddings. At $j=3$, $Q$ itself divides a nonzero coordinate. In summary,
$$
 R\le H_1(l_1),\qquad R\le H_2(l_2),\qquad Q\le H_3(l_3)
 \quad(l_j\equiv jh\bmod n).
$$

Let $u=t\log(7)/2$, $L=n\log\alpha$, $v=\log Q$, $b=\log R$ and $c_0=\log(8)/2$. We have $L<v+c_0$ since $\sqrt8 Q=\alpha^n+\alpha^{-n}$. Choose $l_1$ giving displacement $D=|t\log(\gamma/\sqrt7)-l_1\log\alpha|\le L/2$. Taking $j l_1$ and shifting by $n$ towards the centre at $j=2,3$, and also using the nearest choice at $j=3$, gives
$$
 b\le u+D,\qquad b\le2u+|2D-L|,\qquad
 v\le3u+|3D-L|,\qquad v\le3u+L/2.
$$

* When $3D\le L$, add three copies of the first inequality to the third, then add twice the last. This yields $3v+3b\le12u+2L$.
* When $3D\ge L$, add three copies of the second inequality to twice the third. This yields $2v+3b\le12u+L$.

In either case $v+3b<12u+2c_0$. Exponentiating proves (2). $\square$

### What this gains

The [earlier uniform bound](integral-bound.md#an-effective-increase-in-the-exponent) has $7^s>\alpha^n\exp(2\cdot10^{-15}n)$ for the smaller ratio. In (2) the gain depends on the actual distribution of the factor 3.

* If $A=1$ then $7^s>Q^{5/4}/\sqrt{8\cdot3^{3/2}}$. This applies, for example, if every $z\mid Q$ has $3\parallel S$ and $7\nmid xy$.
* If the least prime divisor is at least $Q^\theta$ with $1/3<\theta\le1/2$, then $A=1$ or $A\ge Q^\theta$. In both cases $7^s>Q^{(1+3\theta)/2}/\sqrt{8\cdot3^{3/2}}$. Two prime factors of size $Q^{1/2+o(1)}$ give exponent $5/4+o(1)$.
* More generally if $7^s\le Q^{1+\eta}$ then (2) gives the narrow interval
$$
 \boxed{\frac{Q^{(1-4\eta)/3}}{12}< A < 2Q^{(1+2\eta)/3}.} \tag{3}
$$
Indeed the upper bound uses $A^3$ and the lower bound uses $(Q/(3A))^{3/2}$. If this interval contains no divisor of $Q$, the larger ratio follows. With $A=Q^{1/3+o(1)}$ the earlier uniform improvement can be stronger than (2).

All three conclusions here assume (H), $3\nmid M$ and the smaller ratio when deriving necessary bounds. No hypothesis on a factor of $Q$ being small relative to the index is used.

## An independent restriction at 2

The split side has even $e$. This gives a second test **even if $3\mid M$**. Under (H) let $b_2=v_2(e)-v_2(M)=v_2(T)>0$. Split $Q=D_+D_-$ according as $w^{nT/2}=+1$ or $-1$ at each full prime power. These are the only possibilities for a norm-one involution, by reduction to the cyclic group at $z$ and the odd order of the reduction kernel. The factor $D_-$ consists of the prime powers where the local order of $w^n$ has 2-part $2^{b_2}$. It is nontrivial.

If $D_+=1$ then $T=2s$. Otherwise $T=s$ is even and
$$
 \boxed{\quad r=s\ \Longrightarrow\quad
 7^s>\max(D_+,D_-)^2/\sqrt8 .\quad} \tag{4}
$$
Indeed $w^s=\delta^{2h}$ for some $h$ under the smaller ratio. The involution $w^{s/2}\delta^{-h}$ equals its own $n$th power, so it has the indicated signs. At time $s/2$ both $D_+$ and $D_-$ divide a nonzero coordinate of the algebraic integer used above, one dividing $Y$ and the other $X$. With $u=s\log(7)/4$ and nearest displacement $D\le L/2$, we get
$$
 \log\max(D_+,D_-)\le u+D,\qquad
 \log Q\le2u+L-2D .
$$
Add twice the first to the second and use $L<\log Q+\log(8)/2$.

For example if $b_2\ge2$, every prime divisor with $\sigma=-1$ belongs to $D_+$ with its full multiplicity. Indeed $z\equiv5\bmod8$ gives $v_2(z+1)=1$. If these factors account for at least $Q^{2/3}$, the smaller ratio requires $7^s>Q^{4/3}/\sqrt8$.

## Testing the ratio on a divisor

The following comparison applies even without (H). Let $j=\epsilon C/2\bmod n$ be the [norm-7 prediction](norm-seven.md#the-prediction). Explicitly, with $\xi^2=-3$ and brackets denoting coefficient extraction,
$$
 C=\frac{[\theta]\,(3+\theta)^{n^2-1}-3[\xi]\,(2+\xi)^{n^2-1}}{n}\bmod n .
$$
Take $3h_0\equiv j\bmod n$, $U=w^{e/3}\delta^{-h_0}$. We have $U^n=F$. For a norm-one element $V=x+y\theta$ define
$$
 I(V)=\gcd(Q,x-1,y),\qquad J(V)=\gcd(Q,2x+1).
$$
These two integers are coprime as $3\nmid Q$. The product $I(V)J(V)$ is the largest divisor on which $V^3=1$. Indeed $V^2+V+1=V(2x+1)$ and at each prime at most one of the scalar factor and the two coordinates of $V-1$ can vanish in the respective tests. This also works for partial prime powers. Under (H) we recover $A=I(F)$ and $B=J(F)$.

**Theorem 3.** We have $I(U)\mid I(F)$ and $J(U)\mid J(F)$. A strict difference in either place proves $r=ns$. This separates the two parts of the [previous comparison](combined-orders.md#testing-all-small-primes-at-once) at exponent $e$ and includes the case $n\mid e$.

**Proof.** Raising to $n$ preserves both the identity and the primitive part since $3\nmid n$. For the converse implication, assume $r=s$, and let $z^g$ be any prime power dividing $Q$ on which $F^3=1$. At this prime power $w^e$ is an $n$th root of unity. We claim it equals $\delta^j$.

Write $E=v_n(e)$. By the [common height theorem](period-gap.md#what-norm-7-adds), if $C=0$ all orders of $w$ modulo the primes have $n$-part at most $n^E$, so $w^e=1$ at $z$. If $C\ne0$, all orders have $n$-part $n^{E+1}$ and the normalized root at $z$ is $\delta^{j/(e/n^E)}$. Raising this root to $e/n^E$ gives $w^e$ there because $w^{ne}=1$ locally. In both cases the equality lifts to $z^g$ since reduction is injective on $n$th roots. Hence $U^3=1$ on every such divisor, and the two divisibilities are equalities. $\square$

Under (H) this test is exact when $C\ne0$ or $n\nmid e$, by the same common height theorem. When $C=0$ and $n\mid e$, equality can leave smaller heights unresolved. The role of $M$ at $n$ can be stated without this exception. Put $m=v_n(M)$ and $a_0=e/n^m$. Then
$$
 r=s\quad\Longleftrightarrow\quad w^{a_0}\in\langle\delta\rangle .
$$
Indeed $a_0/T$ is prime to $n$, and $w^T$ is an $n$th root, so the right side is equivalent to $w^T\in\langle\delta\rangle$. That condition implies $r\mid T$ and excludes $r=ns$ since $T\le2s$. The reverse follows from $s\mid T$ and the $n$th power of $w^T$ being 1. In particular, $C\ne0$ and $n\mid M$ force the larger ratio since $w^e=1$.

## Computations

**Local checks.** The [existing sample](gap-pairs.txt) contains 2,151 distinct $(n,z)$ with $3\mid S$ out of 4,846 sampled divisors. At 469 of them, covering 447 indices and 442 pairs, $9\mid S$ and $7\nmid xy$. This proves local failure of (H) by the quadratic form alone. At 327 of the 2,151, the local half power passes. Every one of these 327 fails $U^3=1$, proving the larger ratio at 316 indices in 313 pairs. The sample was selected for two-divisor comparisons and these results overlap previous coverage. They are not estimates of frequencies among arbitrary prime factors.

Among the 327 local passes, 41 have $9\mid S$. Of these 41, $F=1$ at 15 and $F$ is primitive at 26. The [worked examples](missing-cubic.md#checks-on-the-signs-and-on-the-converse) explain why the split matters.

**Full checks.** At $n=31$, $I(F)=61$, $J(F)=1301$ and $I(U)=J(U)=1$. Both kinds of local passes therefore disprove the smaller ratio, even though $31\mid e$. At the full passes $n=29,41,101,523$ we find $B=Q$, while $n=1301$ has $A=Q$. We also construct $2P_{1301}=X^2+2646u^2$ directly.

**Nine new exclusions.** At the lower indices $n=2k-1$ for
$$
 k=79071,\ 80319,\ 82311,\ 82851,\ 83655,\ 83721,\ 84945,\ 85185,\ 86259
$$
we obtain $I(F)=J(F)=1$. Thus no prime divisor passes (H). This calculation alone says nothing about the ratio at these nine indices. With [6,185 earlier exclusions](combined-orders.md#four-further-exclusions) the total is **6,194 of 7,369** genuine pairs through one million, including all 942 through $k=86{,}870$. The [1,175 remaining pairs](long-remaining.txt#L18) start at 86,871, with 585 and 590 in classes 3 and 9 modulo 12. The consecutive Lean bound remains 11,480.

## Verification and replay

[MissingFactor.lean](MissingFactor.lean) checks the cancellation at 3, the two trace identities, the real bounds on the quadratic forms, the logarithmic inequalities in (2)–(4) from the displayed displacement bounds, conversion to (2), a composition identity and two finite calculations modulo 7. The Pell group arguments, cubic reciprocity, passage to integer representations and the application to the ratio are written proofs.

[Python](check_missing_factor.py) checks both signed formulas of [the cubic note](missing-cubic.md) at all 19,522 eligible primes $7<z\le10^6$ with $z\equiv1\bmod4$. It verifies the sampled Pell prime divisors by trial division in the two allowed classes and constructs their representations by two-dimensional lattice reduction. It also compares [GMP](check_missing_factor.c) with direct two-coordinate powering at all 60 indices of genuine pairs through $k=1{,}000$. Two negative controls change $h_0$ at 29 and 1301, destroying the prediction with $F$ unchanged.

The [nine stored rows](missing-thirds.txt) contain $n,h_0$, the bit length of $Q$, the two coefficients of $w^{e/3}$ and those of $F$ tagged modulo $10^9+7$, then $I(U),J(U),I(F),J(F)$. The program computes all gcds with the complete residues. A full modulus is printed as Q. The default run reads the nine large diagnostics and checks the coverage arithmetic against the earlier list.

~~~sh
d=problems/oeis-a267297
./lab lean "$d/MissingFactor.lean"
cc -std=c11 -Wall -Wextra -Werror -O3 "$d/check_missing_factor.c" $(pkg-config --cflags --libs gmp) -o .local/check-missing
python3 -B "$d/check_missing_factor.py" --controls .local/check-missing
~~~

To recompute the nine large powers in sequence, run the last command with the additional flag `--recompute`.

**Remaining obstacle.** If $Q$ is prime it [passes (H) with ratio 1](period-gap.md#setup). Thus any proof for all genuine pairs would have to rule out simultaneous Pell primality. Even for composites the bounds here allow long periods, and the representation tests constrain the part of the order at 3 without forcing the $n$th roots on different prime factors to disagree.
