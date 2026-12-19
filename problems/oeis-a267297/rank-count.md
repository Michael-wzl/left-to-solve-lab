# How often can two periods fit the same Pell congruences?

December 19, 2026 · [Rank obstruction and examples](rank-obstruction.md) · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2)

For $g=1$ or $3$, let $N_g(Y)$ count ordered pairs of positive integers $i,s\le Y$ with $\gcd(i,s)=g$ that satisfy the [compatibility criterion](rank-obstruction.md#which-period-pairs-can-fit). In other words, there is an odd multiple of three $k$ for which

$$
i\mid P_k A_{j_I},\qquad s\mid A_k P_{j_S},
$$

where $j_I$ and $j_S$ are the two neighbours of $k$ that are $2$ and $0$ modulo 4 respectively. Write $(1+\sqrt2)^j=A_j+P_j\sqrt2$.

For comparison, let $B_g(Y)$ be the count with the same size and gcd conditions when we allow a different odd multiple of three for each side.

**Theorem.** In each of the two gcd classes,
$$
\boxed{\displaystyle N_g(Y)=\frac{Y^2}{(\log Y)^{11/8+o(1)}}.}
$$
Even among pairs passing both individual tests, the fraction that fit together tends to zero. More precisely,
$$
B_g(Y)=\frac{Y^2}{(\log Y)^{13/12+o(1)}},\qquad
\frac{N_g(Y)}{B_g(Y)}=(\log Y)^{-7/24+o(1)}.
$$
These logarithmic exponents are sharp for the stated tests. Each compatible pair even permits arbitrarily large $k$ avoiding any given finite set of prime divisors of the two indices.

**Scope.** Here $i,s$ are candidate period values. We count them over a square of side $Y$, allowing $k$ to vary freely. The argument gives no distribution law for the actual orders of the fixed input at prime-indexed Pell numbers. It proves no density statement about genuine twin pairs.

## The prime densities used in the count

For an odd prime $\ell$, write $d=\rho(\ell)$ for the first positive index at which $\ell$ divides $P_d$. We use the following prime densities.

1. For any fixed finite set $F$ of odd primes, the density among primes $\ell$ of the condition $q\nmid d$ for every $q\in F$ is
   $$
   \prod_{q\in F}\left(1-\frac{q}{q^2-1}\right).
   $$
   In particular $3\nmid d$ has density $5/8$.
2. The condition $4\nmid d$ has density $7/12$. Each of $v_2(d)=0,1$ has density $7/24$. The condition $v_2(d)=2$ has density $1/3$. Each of these events is independent of $3\mid d$.

The first fact follows by inclusion-exclusion from [Sanna, Theorem 1.1](https://arxiv.org/pdf/2008.12506#page=1) with discriminant 8 and root ratio $-(1+\sqrt2)^2$. That ratio is not an odd prime power in $\mathbb Q(\sqrt2)$, as also shown below. For the second fact, see the method for negative-norm units in [Moree, *On the prime density of Lucas sequences*](https://www.numdam.org/item/JTNB_1996__8_2_449_0/). We give a joint calculation at the end to justify the even and mixed conditions.

## Upper bound

For a set of primes of relative density at most $\lambda$ (upper density suffices), the count up to $Y$ of integers supported on it is at most
$$
Y(\log Y)^{\lambda-1+o(1)}.
$$
Indeed the sum of $1/b$ over supported integers $b\le Y$ is bounded by the Euler product through $Y$, at most $(\log Y)^{\lambda+o(1)}$ by partial summation. Sum $\log b$ over the same integers, expanding it over prime powers dividing $b$. After writing $b=ap^j$, the inner sum over $p^j\le Y/a$ is at most $O(Y/a)$ by Chebyshev's estimate. Divide by $\frac12\log Y$ for $b>\sqrt Y$ and count the smaller terms trivially.

There are three positions where the odd part of a rank can divide the index data, namely $k,j_I,j_S$. Denote these by $K,I,S$. Any odd prime can divide at most one of the three positions.

Choose a finite set $F$ of primes $q\ge5$ and put
$$
W=\sum_{q\in F} \frac{q}{q^2-1}.
$$
We can make $W$ as large as desired by divergence of the reciprocal prime sum. Assign each $q$ to the position it divides, assigning it arbitrarily if it divides none. This last convention only enlarges the upper bound. For at least two positions the total weight **not** assigned there is at least $W/2$. A prime $\ell$ whose rank uses either such position must individually avoid all $q$ not assigned to that position. The density of its possibilities for each of these positions is at most $e^{-W/2}$ by fact 1.

For the remaining position, use the rank restrictions from the main proof.

| Remaining position | Allowed prime divisors on the two sides at that position | Sum of the two density bounds |
|---|---|---:|
| $K$ | $v_2(d)=0$ on the inert side and $v_2(d)=1$ on the split side | $7/12$ |
| $I$ | Only on the inert side, with $3\nmid d$ | at most $5/8$ |
| $S$ | Only on the split side, with $3\nmid d$ | at most $5/8$ |

Here $3\mid k$ is essential. If a prime power is used, the rank modulo its underlying prime still divides the prime-power rank and has the same 2-adic valuation. The exceptional primes 2 and 3 do not affect densities.

Consequently, for each assignment the sum of the two upper bounds for the prime densities is at most $5/8+4e^{-W/2}$. Apply the supported-integer bound separately on the two sides and multiply. There are at most $3^{|F|}$ assignments, a constant for fixed $F$. Let $Y$ tend to infinity first, then take $W$ arbitrarily large. This proves the upper bound with logarithmic exponent $2-5/8=11/8$, even without the gcd restriction.

If the two sides can use different $k$, apply the assignment argument to two positions at a time. On the inert side the largest possible density at a single position is
$$
\max\{7/24,(1/3)(5/8)\}=7/24.
$$
Indeed position $I$ needs both $v_2(d)=2$ and $3\nmid d$. The split side has maximum $\max\{7/24,5/8\}=5/8$. The other position on each side contributes at most $e^{-W/2}$. Thus the exponent for the upper bound on $B_g$ is $2-7/24-5/8=13/12$.

## Lower bound for a common index

Set $X=Y/g$. We will take $s=g b$ and $i=g\ell$ with $b$ squarefree and $\ell$ prime, both coprime to 6 and to one another.

**The split side.** Use the set $\mathcal P$ of primes $p>3$ with $3\nmid\rho(p)$, of density $5/8$. There are at least
$$
X(\log X)^{-3/8+o(1)}
$$
squarefree $b\le X$ composed of these primes. To verify this, first take squarefree products $a$ of primes from $\mathcal P$ up to $X^{1/20}$. Their total weight with weights $1/a$ is $\prod(1+1/p)=(\log X)^{5/8+o(1)}$. Under these normalized weights the expectation of $\log a$ is at most $(1/20+o(1))\log X$, using the ordinary prime number theorem even over all primes. Thus a fixed fraction of the weight comes from $a\le X^{1/3}$. Append one prime from $\mathcal P$ in $(X/(2a),X/a]$. There are $\gg X/(a\log X)$ choices by the density asymptotic. The appended prime is uniquely recoverable as the largest factor.

Let $D$ be the product of the odd parts of the ranks of the prime factors of $b$. We have $3\nmid D$ and $\log D=O(\log X)$ because $\rho(p)\le p+1$. Put every one of these ranks at position $S$. The requisite power of two can always be put into $j_S$.

**The inert side.** For each such $b$ we claim there are
$$
\gg \frac{X}{\log X\log\log X}
$$
primes $X/2<\ell\le X$ congruent to 5 modulo 8, with $\gcd(\ell+1,D)=1$ and $\ell\nmid b$. Their ranks are odd and divide $\ell+1$, so can all be used individually at $K$. This gives compatible pairs by the Chinese remainder theorem. Including the factor $g=3$ on both sides is harmless because both products in the definition of $N_g$ contain exactly one factor 3.

To prove the claim, sieve the primes $\ell\equiv5\bmod8$ in that interval, removing $\ell\equiv-1\bmod q$ for every odd prime $q<z=(\log X)^3$. For an odd squarefree product $d$ the removed intersection has density $1/\varphi(d)$ relative to the starting progression. The [Siegel–Walfisz theorem, Montgomery and Vaughan, Corollary 11.19](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24) gives this estimate with error $O_A(X/(\log X)^A)$ by partial summation, uniformly through $d\le z^u$ for any fixed $u$ and $A$. The moduli are $8d$. Take $u$ sufficiently large and then $A>3u+3$. The [fundamental lemma of sieve theory, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) gives the claimed lower bound before the remaining deletions. Indeed this is a dimension-one sieve, with $\prod_{3\le q<z}(1-1/(q-1))\asymp1/\log z$ over primes by Mertens' theorem.

For the $O(\log X)$ prime factors of $D$ at least $z$, delete at most $O((X/z+1)\log X)$ integers. This is negligible. Exclude the at most one prime in the interval dividing $b$. The count is uniform in $b$, so multiplication gives the lower bound with logarithmic exponent $3/8+1=11/8$.

## Lower bound for the individual tests

Use squarefree products of primes above 3, with odd rank on the inert side and rank prime to 3 on the split side. They fit separately by using positions $K$ and $S$ for their respective indices. We must ensure that the two products are coprime before inserting $g$.

Use the small-prime construction above on both sides at once. For each prime $p$ through $X^{1/20}$ let $c_p$ be the number of sides for which it is eligible. Assign it to at most one side. The resulting pairs $(a,b)$ have total weight
$$
\sum \frac1{ab}=\prod_p(1+c_p/p)=(\log X)^{7/24+5/8+o(1)}.
$$
The expectation of $\log(ab)$ is at most $(2/20+o(1))\log X$. A positive fraction of the weight therefore has both $a,b\le X^{1/3}$. As before, append one large eligible prime to each product, requiring that the two appended primes differ. Avoiding a single value costs a negligible fraction of the choices. This gives $\gg X^2/(ab\log^2 X)$ distinct pairs for each such $(a,b)$, with unique recovery from the largest prime on each side. Multiplication by $g$ finishes the proof for $B_g$.

## Joint distribution at 2 and 3

Here are details of the density calculation. Write $K=\mathbb Q(\sqrt2)$, $\alpha=1+\sqrt2$ and $\delta=-\alpha^2$. For primes $\ell>3$, set
$$
\chi=(2/\ell),\quad M=\ell-\chi,\quad a=v_2(M),\quad b=v_3(M).
$$
The rank $d$ is the order of $\delta$ modulo $\ell$. Frobenius gives $\alpha^M=\chi$ and $\delta^{M/2}=(-1)^{M/2}\chi$ in the residue algebra. For $\ell\equiv3,5,7\bmod8$ these give $v_2(d)=2,0,1$, respectively.

To treat $\ell\equiv1\bmod8$ and the 3-part, fix residues specifying $a,b,\chi$ and the class modulo 8. Let
$$
N=2^a3^b,\qquad F=\mathbb Q(\zeta_{2^{\max(3,a+1)}3^{b+1}}),\qquad
L=F(\alpha^{1/N}),
$$
with $\zeta_m$ a primitive $m$-th root of unity. We have $K\subset F$.

First, $\alpha$ is the least unit greater than 1 in the specified real embedding of $K$. A unit $x$ strictly between 1 and $\alpha$ would have coefficient of $\sqrt2$ bounded in absolute value by $(x+1/x)/(2\sqrt2)<1$. This integer would be zero. It follows by scaling by powers of $\alpha$ that every unit is $\pm\alpha^j$. This also proves that $-\alpha^2$ is no proper power in $K$, since a root there would be a unit and even powers are positive.

Neither $\sqrt{\alpha}$ nor the real cube root of $\alpha$ is in $F$. The real field generated by the square root over $\mathbb Q$ is not normal since the conjugate of $\alpha$ is negative. The real cubic extension of $K$ obtained from the cube root is not normal over $K$ either, since $\alpha$ is no cube there. Both would contradict the abelian nature of $F/\mathbb Q$. The roots of unity in $F$ then exclude all square and cube roots of $\alpha$ there.

Now $L/F$ is Galois and its group embeds into the $N$-th roots of unity via the action on $\alpha^{1/N}$. A subgroup of order $e<N$ would put $\alpha^{e/N}$ in $F$, contradicting the preceding exclusions. Also $L/\mathbb Q$ is Galois since the other conjugate of $\alpha$ is $-\alpha^{-1}$ and $F$ contains $\zeta_{2N}$.

Condition on one invertible residue class modulo the conductor used to define $F$. By the [Chebotarev density theorem as stated in Sanna, Theorem 4.5](https://arxiv.org/pdf/2008.12506#page=3), for the 2- and 3-parts of the order of $\delta$ we can count uniformly in the coset over the specified automorphism of $F$. These events are conjugacy invariant since changing the prime above $\ell$ replaces $\delta$ at most by its inverse. The two components of the translating root of unity, of orders dividing $2^a$ and $3^b$, vary independently.

Put $D=3^b$, $\gamma=\alpha^{1/D}$. The Frobenius image of $\gamma$ is $\zeta_D^j\gamma$ if $\chi=1$, and $-\zeta_D^j\gamma^{-1}$ if $\chi=-1$, with $j$ uniform modulo $D$. Reducing at the chosen prime gives
$$
\delta^{M/D}=\zeta_D^{2j}.
$$
Thus the conditional probability of $3\nmid d$ is $3^{-b}$. For any fixed 2-adic class the density of $b=0$ is $1/2$ and that of each $b=t\ge1$ is $3^{-t}$ by counting progressions. This gives $1/2+\sum_{t\ge1}3^{-2t}=5/8$ for $3\nmid d$, independently of the 2-part.

When $\ell\equiv1\bmod8$, we have $a\ge3$. The same calculation with the $2^a$-th root of $\alpha$ gives
$$
\delta^{M/2^a}=-\zeta_{2^a}^{2j'}
$$
for uniform $j'$ modulo $2^a$. This is uniform among the even powers. The conditional probabilities of $v_2(d)=0,1,2$ are respectively $2^{1-a},2^{1-a},2^{2-a}$. Each exact value $a\ge3$ on this branch has absolute density $2^{-a}$. The tails of both the 2-adic and 3-adic sums are bounded by densities of progressions tending to zero, so taking limits of the finite calculations is valid. Adding the other three classes modulo 8 gives

| $v_2(d)$ | 0 | 1 | 2 | $\ge3$ |
|---|---:|---:|---:|---:|
| Prime density | $7/24$ | $7/24$ | $1/3$ | $1/12$ |

In particular, the rank table gives the following restrictions on **one prime at a time**. These densities alone would miss the conflicts among several primes.

| Forbidden as a divisor of | Condition | Density | Count among 41,537 odd primes through 500,000 |
|---|---|---:|---:|
| Inert period | $v_2(d)=1$ or $v_2(d)\ge3$ or both $v_2(d)=2$ and $3\mid d$ | $1/2$ | 20,739 |
| Split period | $v_2(d)\ne1$ and $3\mid d$ | $17/64$ | 11,006 |
| Either period | $12\mid d$ | $5/32$ | 6,462 |

The [finite checks](check_rank_obstruction.py) use only modular Pell arithmetic. The density and counting proofs here are written arguments.
