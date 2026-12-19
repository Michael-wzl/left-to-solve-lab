# Two bounds from the integral numerator of the norm-7 input

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Integral and rational inputs](integral-seven.md)

Let $\theta=\sqrt2$, $\alpha=1+\theta$, $\alpha^n=A_n+P_n\theta$, $\delta=-\alpha^2$ and
$$
 \gamma=3+\theta,\qquad w=\gamma/\bar\gamma .
$$
Take either index $n$ of a genuine pair $2k\pm1$ with $k\ge7$ odd. Write $Q=P_n$, $A=A_n$, $\epsilon=(2/n)$ and $e=(Q-\epsilon)/(2n)$. The question asks whether $w^{ne}=1\bmod Q$ on both sides forces $r_n=n s_n$ on at least one side. Here $r_n$ is the first $a>0$ with $w^a=\pm\delta^h$ and $s_n$ the first $a>0$ with $w^{na}=\pm1$, using one global sign.

We give two sufficient conditions for the larger ratio. One uses the predicted exponent, the other is uniform in that exponent and works even if the available signed period is known only on a large divisor. **Neither is known to apply at one neighbour of every pair.**

## A bound using the predicted exponent

Suppose $n\nmid e$. Let $j$ be the [norm-7 prediction](norm-seven.md#the-prediction) and put
$$
 b=j/e\bmod n,\qquad \rho=\log\alpha,\qquad
 \kappa=\frac{\log(\gamma/\sqrt7)}{\rho},\qquad
 x_a=\min_{h\equiv ab\bmod n}|\kappa a-h|.
$$
All logarithms are natural. We have $0\le x_a\le n/2$. The quantity $x_a$ uses only the index and the proposed time.

**Theorem 1.** If $M>1$ divides $Q$, $a>0$ and $w^{na}=\tau\bmod M$ with $\tau=\pm1$, then
$$
 \boxed{\quad M>7^{a/2}\alpha^{x_a}\quad\Longrightarrow\quad r_n=n s_n .\quad} \tag{1}
$$
In particular with $M=Q$ and $n\ge97$, it is enough that
$$
 a\le 2n/3\quad\text{and}\quad x_a\le n/4 . \tag{2}
$$

**Proof.** Suppose $r_n=s_n$. We first justify the local identity
$$
 w^a=\tau\delta^{ab}\pmod M. \tag{3}
$$
Under the full half power at this index, the smaller ratio implies $w^e=\delta^j\bmod Q$ by the [return prediction](norm-seven.md#the-prediction). Raising the local sign to $e$ gives $\tau^e=1$, and the two sides of (3) now have identical $n$th and $e$th powers. These exponents are coprime.

For completeness the same identity holds even without assuming the half power. By the [common height calculation](period-gap.md#what-norm-7-adds), when $r_n=s_n$ and $n\nmid e$ the order of $w$ has $n$-part at most $n$. Hence $n\nmid s_n$. The [congruence for every return](norm-seven.md#the-prediction) gives $(w\delta^{-b})^{2s_n}=1\bmod Q$. The element $\tau(w\delta^{-b})^a$ has $n$th power 1 at $M$ and order dividing $2s_n$, so it is 1 there. This proves (3).

Choose $h$ attaining $x_a$ and write
$$
 X+Y\theta=\gamma^a\alpha^{-h}\in\mathbb Z[\theta].
$$
Its ratio to its conjugate is $\tau\bmod M$. Thus $M\mid Y$ for the positive sign and $M\mid X$ for the negative sign. Neither coordinate is zero. At $\theta=-3\bmod7$ the expression vanishes, while at $\theta=3\bmod7$ it is nonzero. If a coordinate vanished over the integers the two evaluations would agree up to sign.

The larger absolute value of the two real embeddings is exactly $7^{a/2}\alpha^{x_a}$. Both absolute coordinates are bounded by this number, proving (1). For (2), use $Q>\alpha^n/3$ and
$$
 (3\rho/4-\log(7)/3)n>\log3\quad(n\ge97).
$$
Here $\rho>0.881$, $\log 7<1.946$ and $\log 3<1.1$. $\square$

**Example.** For $n=19$, $37\mid Q$, $a=1$, we have $w^{19}=1\bmod37$ and $b=3$. Now $\gamma\alpha^{-3}=-11+8\theta$. The necessary divisibility $37\mid8$ fails. At $n=619$, $1237\mid Q$, $a=3$ gives sign $-1$ and $ab\equiv7\bmod619$. Here $\gamma^3\alpha^{-7}=-953+674\theta$, so $1237\mid953$ would be required. The second example illustrates the negative sign without assuming the full half power.

**Application with no upper bound on the smaller prime.** Suppose $Q=z_1z_2$ is a product of distinct primes and $w^{ne}=1\bmod Q$. Write
$$
 G=\gcd(z_1-(2/z_1),z_2-(2/z_2)),\qquad d=G/(2n).
$$
The [two-factor sign argument](order-seven.md#two-prime-factors-with-no-size-cutoff) gives $w^{nd}=\pm1\bmod Q$ with a common sign. Thus for $n\nmid e$, $n\ge97$, the larger ratio follows whenever
$$
 \boxed{G\le4n^2/3,\qquad x_d\le n/4.}
$$
This extends the earlier sufficient cutoff $G\le0.9n^2+12n$ in the indicated range of $x_d$. The earlier cutoff needs no condition on $x_d$. Neither estimate guarantees a suitable factorization.

### How many proposed times does this exclude?

Assume (H) and $r_n=s_n$. Then $s_n\mid e$ and $w^{ns_n}=\pm1$. We enumerated every divisor $a\le2n/3$ of $e$ for each genuine index $n\ge163$ through $k=10^6$. In this range $n\nmid e$ was checked directly. The [script](check_integral_candidates.py) first removes $7^a\le10^6Q$ by the earlier [finite certificate](order-seven.md#a-uniform-lower-bound-for-returns). It then applies (1) with $M=Q$.

| Indices studied | Divisors left by the earlier bound | Further exclusions | Of those, $a\ge n/2$ | Indices with no time left | Newly empty |
|:---|---:|---:|---:|---:|---:|
| All 14,726 | 1,126,856 | 872,112 | 613,129 | 2,924 | 1,958 |
| 2,470 from the [1,235 unresolved pairs](integral-remaining.txt) | 204,147 | 157,910 | 111,102 | 489 | 310 |

**What follows for actual pairs?** Among those 1,235 pairs, at 437 exactly one side has an empty list and at 26 both sides do. At each such side, under (H), either the ratio is $n$ or $s_n>2n/3$. For example, if the Pell number on an empty side is the product of two distinct primes and $G\le4n^2/3$, (H) forces the larger ratio there, with no further condition on $x_d$. A longer period can still occur. The table alone adds no excluded pair.

At $k=78{,}885$ take $n=157{,}771$, $b=63{,}486$. The only divisors in the interval after the earlier bound are $85{,}695$ and $97{,}215$. Their closest exponents $h$ are $15{,}377$ and $105{,}512$. The corresponding distances are about $34{,}392.01$ and $49{,}052.52$. Both satisfy the strict inequality in (1), even though the latter exceeds $n/4$. The checker also computes the entire integer $e$ here and tries every possible divisor in the interval directly.

**Completeness of the list.** If a prime $\ell$ divides $e$, then $\ell\mid Q^2-1=P_{n-1}P_{n+1}$. For odd $\ell$ the first index with $\ell\mid P_j$ is the order of $\delta$ modulo $\ell$, since $\alpha/\bar\alpha=\delta$. This order divides $\ell-(2/\ell)$. Remove prime factors of this known multiple as long as the corresponding Pell term remains zero modulo $\ell$. The rank for 2 is 2. It suffices to consider $n$ adjacent to multiples of the rank. For each candidate determine the valuation by testing $P_n\equiv\epsilon\bmod 2n\ell^j$ successively. Taking products of the resulting prime powers up to the cutoff now lists every possible divisor, including those with powers of 2.

**Rounding.** The computation uses rational upper and lower bounds on the exponential series, with a geometric tail. It brackets $\rho,\log 7$ and $\log(10^6/\sqrt8)$ in intervals of width $10^{-12}$. Since $Q=\alpha^n(1+\alpha^{-2n})/\sqrt8$ and $\alpha^{-2n}<10^{-12}$, the script checks that both endpoints give the same integer cutoff for the earlier test at every index. For (1) it uses $|\kappa-0.580769179645|<10^{-12}$. Distance to a fixed arithmetic progression changes by at most the perturbation. Thus rounding the distance upwards by $a\cdot10^{-12}$ and using $\log 3<1.1$ gives a sufficient strict test against $\alpha^n/3$.

## An effective increase in the exponent

Put $\lambda=\alpha^n$ and $c=2\cdot10^{-15}$. The small constant below is intentional.

**Theorem 2.** Suppose $M>1$ divides $Q$, $H=Q/M$, and $w^a=\pm\delta^h\bmod M$ for $a>0$. Then
$$
 H^2\le\exp(cn)\quad\Longrightarrow\quad
 \boxed{7^a H^2>\lambda\exp(cn).} \tag{4}
$$
In particular for the full modulus,
$$
 r_n>\frac{\rho+c}{\log 7}\,n .
$$
If instead we only know $w^{na}=\pm1\bmod M$, the inequalities $H^2\le\exp(cn)$ and $7^a H^2\le\lambda\exp(cn)$ force $r_n=n s_n$. Indeed if $r_n=s_n$, the group generated by $w,\delta$ modulo global signs is [cyclic](period-gap.md#two-prime-divisors-suffice). Its image modulo signs at $M$ remains cyclic, and $\delta$ still has order $n$. Thus $w^a$ must equal a signed power of $\delta$ there, contradicting (4).

For scale, the earlier [finite certificate](order-seven.md#a-uniform-lower-bound-for-returns) gives $7^a>10^6Q$ on the full modulus. It is stronger in the computational range. Inequality (4) overtakes it only near $n=6.4\cdot10^{15}$. The [asymptotic $r_n/n\to\infty$](lift-returns.md#why-the-asymptotic-bounds-are-stronger) is stronger eventually, but supplies no effective starting point.

### Proof of (4)

For $n<5\cdot10^{15}$, we have $H\le\exp(cn/2)<\exp(5)$. If $n\ge 75$ this forces $H=1$ since each prime factor is at least $2n-1$. For $n<75$ the same conclusion follows from $\exp(cn/2)<2$. The finite certificate applies since $\exp(cn)<\exp(10)<10^6/3$ and $Q>\lambda/3$.

Now take $n\ge5\cdot10^{15}$. Suppose both $H^2\le\exp(cn)$ and $7^a H^2\le\lambda\exp(cn)$. In particular $a<n$. As in the first proof, one coordinate of $\gamma^a\alpha^{-h}$ is divisible by $M$. Multiply by $H$ and, for the negative sign, also by $\theta$. The resulting element belongs to
$$
 \mathbb Z+Q\theta\mathbb Z=\mathbb Z+\lambda\mathbb Z
$$
and has absolute norm $R H^2 7^a$ with $R=1$ or $2$. Multiplication by powers of $\lambda$ preserves this lattice and the absolute norm, since $\lambda^2=2A\lambda+1$.

Choose $u+v\lambda$ in that orbit minimizing $|u|+|v|$. Neither coordinate vanishes, by the two evaluations at 7 used above, since $7\nmid H$ and $\lambda$ is a unit. Comparing the two neighbours gives $|u|\le|u+2Av|$ and $|v|\le|v-2Au|$. Take $(U,V)=(|u|,|v|)$ for $uv>0$, and reverse the order otherwise. Thus
$$
 R H^2 7^a=U^2+2AUV-V^2>AUV,\qquad 0<V\le AU. \tag{5}
$$
This is the [same reduction](order-seven.md#reduction-to-a-binary-quadratic-form) with the cofactor retained. It uses no coprimality of $U,V$. Since $A=(\lambda-\lambda^{-1})/2$ we obtain $UV<5\exp(cn)$. The integers $R H^2$ and $UV$ have opposite parity by (5). For $R=2$ the norm has exactly one factor of 2, so $U,V$ are both odd.

Consider the real linear form
$$
 \Lambda=a\log7-n\log\alpha+\log\frac{R H^2}{UV}.
$$
The last logarithm is nonzero by parity. The form itself is nonzero since $\lambda$ is irrational. Substituting (5) gives
$$
 \exp(\Lambda)-1=\frac{U^2-V^2}{UV\lambda}-\lambda^{-2},
 \qquad |\exp(\Lambda)-1|<6\exp((c-\rho)n).
$$
Here $|U^2-V^2|\le (UV)^2$. The last bound is below $1/2$, so
$$
 \log|\Lambda|<\log12+(c-\rho)n<-0.87n. \tag{6}
$$

We use [Matveev, Izvestiya Mathematics 64 (2000), Corollary 2.3, equations (1.3), (2.4), (2.6)](https://doi.org/10.1070/im2000v064n06ABEH000314). The important point is the **division by the last height** in the coefficient parameter. See also [Bugeaud, Theorem 1.1, (1.4)](https://arxiv.org/pdf/2209.00275#page=2). We spell out the constants because replacing that parameter by the largest coefficient would lose the uniform improvement.

For three positive real algebraic numbers in this real quadratic field take upper bounds $A_i$ for the maximum of twice the absolute logarithmic Weil height, the absolute real logarithm and $0.16$. In the order displayed in $\Lambda$, we can take
$$
 A_1=4,\qquad A_2=1,\qquad A_3=5\cdot10^{-15}n.
$$
Indeed $2h(\alpha)=\rho$, while twice the rational height of the final argument is at most $2\log5+2cn<A_3$. The degree is 2, and Matveev's real-field parameter is 1. With $(b_1,b_2,b_3)=(a,-n,1)$ the allowed parameter and constant satisfy
$$
 B=\max(1,\max_i |b_i| A_i/A_3)\le 8\cdot10^{14},\qquad
 C_1(3)\le(3\exp(1)/2)\,30^6\,3^{3.5}<1.4\cdot10^{11}.
$$
In particular $\log(\exp(1)B)<36$. The corollary gives
$$
 \log|\Lambda|>
 -C_1(3)\cdot 4 A_1A_2A_3(1+\log2)(1+\log B)
 >-0.68544n .
$$
This contradicts (6). The [rational checks](check_integral_seven.py) verify the numerical comparisons using bounds on the exponential series. $\square$

### Removing the cofactor restriction at a smaller rate

For any $M>1$ and the same return hypothesis, one gets the weaker uniform estimate
$$
 7^a H^2>\frac{Q^2}{\lambda}\exp(10^{-30}n). \tag{7}
$$
For $H^2\le\exp(cn)$ this follows from (4). Otherwise $\log H>10^{-15}n$. The [lattice area bound](order-seven.md#products-of-factors-with-a-common-period) for a signed return gives $(\log M)^2\le (\log7)\rho n a$. Only the relations $\delta^n=1$ and $w^a\delta^{-h}=\pm1$ at $M$ are used there. Completing the square yields
$$
 \log(7^aH^2)\ge
 2\log Q-n\rho+\frac{(n\rho-\log M)^2}{n\rho}.
$$
The last term exceeds $10^{-30}n$ since $\log M<n\rho-\log H$ and $\rho<1$. This proves (7).
