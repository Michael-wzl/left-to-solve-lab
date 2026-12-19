# When can both neighbours pass the fixed Pell lift?

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Integer lift on the board, #2871291](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2870327)

The [previous note](pell-lift.md) showed that many inputs detect a composite prime-index Pell number. Here we fix just one,

$$
w=\frac{3+\sqrt2}{3-\sqrt2}=\frac{11+6\sqrt2}{7}.
$$

Does it catch at least one neighbour for **every** odd $k\ge7$ with $p=2k-1$ and $t=2k+1$ prime? This would settle H2. Allowing the input to vary makes the existence of a failure equivalent to H2 by Theorems 1 and 2 of the previous note, using its strengthened test.

**Partial answer.** A simultaneous pass forces two long periods whose gcd divides 3. Separately, for every prime factor $z$ the gcd of its norm-one group order and the required exponent must grow at least quadratically in $\log z$. This rules out a family of factorizations even when both factors are large. We also give a polynomial bound in the bit length on auxiliary inputs for a related family.

**The gap.** The gcd test already misses $k=15$. The divisor bound holds automatically when the Pell number itself is prime. Neither argument forces failure at the prescribed exponent on every pair. A separate computation found a failure on at least one side at all 237 genuine pairs through $k=15{,}000$.

## Return to the Pell subgroup

Write $s^2=2$, $\alpha=1+s$, $\beta=\alpha^2$ and $\alpha^j=A_j+P_j s$. For $n=p,t$ put

$$
Q_n=P_n,\qquad \epsilon_n=(2/n),\qquad
T_n=Q_n-\epsilon_n,\qquad e_n=\frac{T_n}{2n}.
$$

Here $(2/n)$ denotes the Legendre symbol. The residue of $Q_n$ modulo 8 is 1 if $\epsilon_n=1$ and 5 otherwise. The exponent $e_n$ is integral by Frobenius modulo $n$. The norm-one group is taken in the algebra of coefficient pairs over $\mathbb Z/Q_n\mathbb Z$, with multiplication using $s^2=2$. The denominator 7 is invertible because every prime divisor of $Q_n$ is $1\bmod4$.

Call $a$ a **return** if $w^a$ belongs to $B_n=\langle\beta\rangle$ modulo $Q_n$. Equivalently, its odd first and even second representatives in $[-Q_n,Q_n)$ have integer norm 1, by the [lift criterion](pell-lift.md#why-the-lift-works). Define $r_n$ as the least positive return. It is the order of the image of $w$ in the quotient by $B_n$. Thus

$$
\text{the short lift passes at }n \quad\Longleftrightarrow\quad r_n\mid e_n.
$$

The test below uses no descent through prime powers.

### The common divisor is at most three

The residues $p,t$ are either $1,3$ or $5,7$ modulo 8, so $\epsilon_t=-\epsilon_p$. The identity
$U^2+V^2-6UV=-4$ for $U=P_p,V=P_t$ follows by inserting $V=2A_p+3P_p$ and $A_p^2-2P_p^2=-1$.
With $x=p e_p$, $y=t e_t$ and $c=\epsilon_p$, substitute $U=c+2x$, $V=-c+2y$ and divide by four. This gives

$$
x^2+y^2-6xy+4c(x-y)+3=0.
$$

Hence $\gcd(x,y)\mid3$. In fact both $e_n$ are divisible by 3. At odd indices $1,3,5,7\bmod8$ the Pell residues modulo 3 are $1,-1,-1,1$ respectively, with period 8. Also $n>3$. Consequently

$$
\gcd(e_p,e_t)=3,\qquad \gcd(T_p,T_t)=6.
$$

**Theorem 1.** If both sides pass the short lift, then $\gcd(r_p,r_t)\mid 3$. The first positive return common to both sides is greater than $pt/48$. Along any unbounded sequence of simultaneous passes the ratio of this common return to $pt$ tends to infinity.

The gcd assertion follows immediately from $r_n\mid e_n$. The common return is their least common multiple, so the two lower bounds follow from $r_n>n/4$ and $r_n/n\to\infty$, proved below.

| $k$ | $r_p$ | $r_t$ | gcd | Lower test | Upper test |
|---:|---:|---:|---:|:---:|:---:|
| 9 | 4,148 | 89,528 | 4 | fail | fail |
| 15 | 30,731,367 | 34,362,384 | 3 | pass | fail |
| 21 | 5,325,792,744,111 | 118,399,262,140,768 | 133 | pass | fail |

At $k=15$ we have $e_t=4{,}188{,}992{,}304$, which is not a multiple of $34{,}362{,}384$. This illustrates the information lost in taking just the gcd. The [verification](check_lift_returns.py) proves each listed order by testing the proposed time and its quotient by every prime factor, against all $2n$ powers in $B_n$.

**Mixed exponents.** If the lower side passes, $a e_p+b e_t$ cannot be a return on that side for any integer $a\ge0$ and $1\le b\le p/12$. Otherwise $r_p$ divides $e_p$ and $b e_t$, hence divides $3b$, contradicting $r_p>p/4$. Exchange the sides for the second statement. In particular, if both pass then $e_p+e_t$ gives a nonreturn on **both** sides. This does not contradict primality. The sum is a different exponent from the two prescribed ones.

### Why returns take a long time

Put $\delta=\alpha/\bar\alpha=-\beta$. It has order $n$ and $B_n=\{\pm\delta^j\}$, since $\beta^n=-1$. If $a>0$ is a return, we can choose $0\le b\le(n-1)/2$ and $u\in\{1,-1\}$ so that $w^a\delta^{ub}=\pm1$. Set

$$
X+Ys=(3+s)^a(1+us)^b.
$$

The quotient of this element by its conjugate is $w^a\delta^{ub}$. Since 2 and $s$ are units modulo $Q_n$, the condition is exactly $Q_n\mid X$ or $Q_n\mid Y$.

Neither coordinate can vanish over the integers. At $s=-3\bmod7$ the expression vanishes, and at $s=3\bmod7$ it is nonzero. These evaluations would agree up to sign if either coordinate vanished. On taking absolute values in the recurrence we obtain

$$
|X|\le A_{2a+b},\qquad |Y|\le P_{2a+b}.
$$

Indeed $(3,1)$ is bounded coordinatewise by $(3,2)$, the pair for $\alpha^2$. If $4a\le n$, then $2a+b<n$. Both coordinates are strictly smaller in magnitude than $P_n$, since $A_j+P_j=P_{j+1}$. This contradiction proves $r_n>n/4$.

[Lean](LiftReturns.lean) checks this estimate using the integer coefficients and verifies the reduction from a return in the quotient of a unit group to the centered divisibility condition. It also proves $\gcd(e_p,e_t)\mid3$ under the given sign equations and the mixed-exponent statement. The theorem `fixed_pair` combines the steps to give the $pt/48$ bound directly from the power memberships in two rings of the indicated characteristics. The asymptotic and local arguments below are written proofs.

## A constraint at every prime factor

Write $Q=Q_n$, $T=T_n$. For each prime $z\mid Q$, define

$$
\sigma_z=(2/z),\qquad m_z=z-\sigma_z,\qquad g_z=\gcd(T,m_z).
$$

**Theorem 2.** If $w^T=1$ modulo $Q$, in particular if the short lift passes, then every such $z$ satisfies

$$
\boxed{\quad g_z\ \ge\ \frac{2(\log z)^2}{\log 7\log(1+\sqrt2)}.\quad}
$$

For any fixed $\eta>0$, along passing indices with $z\ge Q^\eta$ one has $g_z/n^2\to\infty$. There is no restriction on the number of other prime factors or their sizes.

The local norm-one group is cyclic of order $m_z$. Both $w$ and $\beta$ lie in its subgroup of order $g_z$, because $\beta^n=-1$ and $2n\mid T$. This subgroup contains $-1$. In the quotient by the two signs there are only $g_z/2$ places for the points $w^a\delta^b$.

### An integer version and a worked example

Take integers $A,B\ge0$ with $\max(A_{2A+B},P_{2A+B})<z$ and $B<n$. Then
$$
g_z\ge 2(A+1)(B+1).
$$

Indeed the points with $0\le a\le A$, $0\le b\le B$ are distinct up to sign. A collision with different first exponents gives the same divisibility argument as before, now with the absolute differences of the exponents, modulo $z$. If only the second exponents differ, recall that $\delta$ has odd prime order $n$ at every $z\mid Q$ since $\delta^n=1$ and its second coordinate is $-2$.

At $k=75$ the indices are $149,151$. The smaller prime factor of $P_{149}$ already exceeds $15$ trillion. In full,

$$
P_{149}=15{,}258{,}494{,}974{,}757\cdot z,\qquad
z=25033433662289323209446285522381470904942857.
$$

Here $g_z=894$. But $\max(A_{110},P_{110})<z$. Taking $A=27$, $B=56$ would require $g_z\ge2\cdot28\cdot57=3192$. Thus **the lower lift must fail**. This proof uses the factorization but never evaluates the long power.

The larger factor comes from [OEIS A264137, row 149](https://oeis.org/A264137/b264137.txt). The [code](check_lift_returns.py) verifies the product and certifies both primes independently. For the large entries in the certificate it checks a variant of the $N+1$ test. For a candidate $N$ choose $d$ with $\gcd(N,2d(1-d))=1$. Check that the coefficient of $\sqrt d$ in $(1+\sqrt d)^{N+1}$ vanishes modulo $N$, and that the corresponding coefficient at $(N+1)/r$ is coprime to $N$ for each listed distinct prime $r\mid N+1$. At any prime $\ell\mid N$ the ratio $(1+\sqrt d)/(1-\sqrt d)$ therefore has order divisible by every listed $r$. Its order divides $\ell-(d/\ell)$ by Frobenius. The product of the listed primes exceeds $\lfloor\sqrt N\rfloor+1$, so $\ell>\sqrt N$. This proves primality. The smallest entries use trial division.

### The sharper bound

Use the positive real embedding for the rest of the size estimates. Set
$$
c=\tfrac12\log7,\qquad d=\log((3+\sqrt2)/\sqrt7),\qquad B_0=\log\alpha.
$$
Let $\Lambda\subset\mathbb Z^2$ consist of pairs with $w^a\delta^b=\pm1$ modulo $z$. The subgroup count above gives $[\mathbb Z^2:\Lambda]\le g_z/2$.

For any nonzero $(a,b)\in\Lambda$, replace the vector by its negative if needed so $a\ge0$. Write $X+Ys=(3+s)^a\alpha^b$, allowing negative $b$ since $\alpha$ is a unit. One coordinate is divisible by $z$. Neither is zero by the argument modulo 7 when $a>0$, and by the ordinary Pell coefficients when $a=0$ and $b\ne0$. The larger absolute value of the two real embeddings is therefore at least $z$. Taking logarithms gives

$$
c|a|+|da+B_0 b|\ \ge\ \log z.
$$

The linear map $(a,b)\mapsto(ca+da+B_0 b,ca-da-B_0 b)$ turns the left side into the maximum of the absolute coordinates. Its absolute determinant is $2cB_0$. The open squares of side $\log z$ centered at the transformed lattice points are disjoint. Their area cannot exceed the area of a fundamental parallelogram per point, as is seen by reducing one square modulo the lattice. Hence

$$
(\log z)^2\le 2cB_0 [\mathbb Z^2:\Lambda]\le cB_0g_z.
$$

This proves the displayed bound. With $Q$ itself in place of $z$, the image of the integer lattice modulo signs has exactly $n r_n$ elements, without any test assumption. The same proof gives $r_n\ge(\log Q)^2/(n\log7\log\alpha)$.

### Why the asymptotic bounds are stronger

We use [Corvaja and Zannier, Corollary 1, equation (1.3)](https://arxiv.org/pdf/math/0311030#page=2). For multiplicatively independent $u,v$ in a fixed finitely generated multiplicative group of a number field, the sum of the common vanishing orders of $u-1,v-1$ outside a fixed set of places, weighted by normalized logarithms, is $o(\max(h(u),h(v)))$ as the maximum logarithmic height tends to infinity.

Take $M=Q$ or $M=z\ge Q^\eta$ for fixed $\eta>0$. If $w^a\in\langle\beta\rangle$ modulo $M$ for some $1\le a\le Cn$, we have
$$
u=\delta^n\equiv1,\qquad v=\pm w^a\delta^b\equiv1\pmod M,\qquad |b|\le n/2.
$$
Both belong to the group generated by $-1,\delta,w$ in $\mathbb Q(\sqrt2)$. They are multiplicatively independent. At the prime above 7 given by $s=-3$ the valuation of $u$ is zero and that of $v$ is $a$. Also $u$ has infinite order. Their heights are $O_C(n)$ and the first grows linearly. The common vanishing outside the infinite places and 7 contributes at least $\log M$ by divisibility by the ideal $(M)$, with the absolute normalization of heights. This is $\gg_\eta n$, a contradiction for all sufficiently large $n$.

Thus the least return modulo $M$ divided by $n$ tends to infinity. For $M=Q$ this proves Theorem 1's asymptotic assertion. For $M=z$ and a passing input the local group of size $g_z$ contains $\langle\beta\rangle$ of size $2n$. The local return time divides $g_z/(2n)$, proving the remaining part of Theorem 2. No effective starting index is claimed.

### Which factorizations does this exclude?

Let $H=Q/z$ and $\sigma_H=(2/H)$, using a Jacobi symbol with value 1 at $H=1$. Then $\epsilon_n=\sigma_z\sigma_H$ and
$$
g_z=\gcd(z-\sigma_z,H-\sigma_H)
$$
by reduction of $Q-\epsilon_n$ modulo $z-\sigma_z$. Primality of $H$ is unnecessary.

* If $Q=zH$ is a product of two primes, choose $z$ to be the larger. For each fixed $C>0$, once $n$ is sufficiently large, $g_z\le Cn^2$ forces failure. The explicit logarithmic bound above also applies at finite $n$. Neither bound requires the smaller factor to lie below a search cutoff.
* For two distinct prime factors of the same sign, $g_z$ divides their difference. Thus a gap at most $Cn^2$ between those two factors of a semiprime suffices for all large $n$.
* For a prime $Q$, the only choice is $z=Q$ and $g_z=T$. The argument cannot reject that side. These implications make no assertion about how often such factorizations occur.

## Small auxiliary inputs when the shared order is small

**A fixed list.** Even adding one input gives a higher power of $n$ in Theorem 2. For instance, if $z\ge Q^\eta$ and both $w$ and $(5+2s)/(5-2s)$ pass, then $g_z/n^3\to\infty$ along such indices.

In general, fix $h$ elements $\gamma_i\in\mathbb Z[\sqrt2]$ of absolute norms equal to distinct odd primes. Take the inputs $w_i=\gamma_i/\bar\gamma_i$. For large $n$ their denominators are invertible since all prime factors of $Q$ are at least $2n-1$. If all pass even ordinary powering, $g_z/n^{h+1}\to\infty$ for $z\ge Q^\eta$. To prove this, fix $K>0$ and form all products $\prod_i w_i^{a_i}$ with $0\le a_i\le Kn$. They are distinct modulo $\langle\beta\rangle$ at $z$ for all sufficiently large $n$. A collision would give the preceding height argument with $v=\pm\delta^b\prod_i w_i^{a_i-a'_i}$, $|b|\le n/2$. At a prime over the norm of a generator whose exponents differ, $v$ has nonzero valuation. The fixed group and height estimates still apply. Thus $g_z/(2n)\ge(\lfloor Kn\rfloor+1)^h$ for every fixed $K$ eventually, as required.

**A growing list.** We can also bound the proportion of failing inputs drawn from small primes.

**Theorem 3.** Suppose that for at least one prime $z\mid Q$,
$$
g_z\le z^{1-\delta_0}\quad\text{for a fixed }0<\delta_0<1.
$$
Fix $C>1/\delta_0$ and put $Y=(\log z)^C$. Among primes $r\le Y$ with
$r\equiv1,7\bmod8$ and $r\not\equiv1\bmod n$, all but a fraction $O_{C,\delta_0}((\log z)^{1-C\delta_0})$ give **failures of the short lift** for the inputs below. The assertion is asymptotic as $n\to\infty$. In particular an eligible witness occurs by $(\log Q)^C$, so the search does not require $z$ as input.

For example, if $Q$ has a proper prime divisor $z\ge Q^{2/3}$, then $g_z\le Q/z+1\le z^{1/2}+1$. Any fixed $C>2$ works by taking $1/C<\delta_0<1/2$. This covers factorizations in which the smaller factor can also be exponentially large in $n$. The [previous bound for arbitrary composites](pell-lift.md#witnesses-from-primes-that-cannot-be-factors) is subexponential in the bit length. The present bound is polynomial under the displayed hypothesis.

**Proof.** As [before](pell-lift.md#witnesses-from-primes-that-cannot-be-factors), at each eligible prime fix an element $\pi_r$ of norm $-r$ in $\mathbb Z[\sqrt2]$ and take $w_r=\pi_r/\bar\pi_r$. Such primes cannot divide $Q$. A divisor must be $1\bmod4$ and, if $1\bmod8$, also $1\bmod n$ by the order of $\beta$. Switching to the conjugate generator inverts the point.

Let $m$ count the eligible primes for which $w_r^T=1$ modulo $Q$. Their images modulo $z$ belong to a group of order $g_z$, as does $\delta$. Set
$$
j=\left\lfloor\frac{\log(z/16)}{\log Y}\right\rfloor.
$$
For large $z$ this is positive. If $m\ge j$ then
$$
2^j\binom mj\le g_z.
$$
To see this, choose any $j$ passing primes, orient each independently by using $\pi_r$ or $\bar\pi_r$ and form the product. Its absolute norm $D$ is squarefree and at most $Y^j\le z/16$. Multiply by a power of $\alpha$ to obtain $\theta$ with $\sqrt D\le|\theta|<\alpha\sqrt D$, hence $|\bar\theta|\le\sqrt D$. This changes its ratio to its conjugate by a power of $\delta$.

Two equal ratios modulo $z$ would make $\theta_1\bar\theta_2-\bar\theta_1\theta_2$ a multiple of $2\sqrt2\,z$ of absolute value at most $2\alpha z/16$. It must be zero. The coefficient pairs are primitive since their norms are squarefree, so the elements coincide up to sign. This recovers the chosen primes. At each of them precisely one of the two evaluations of $\sqrt2$ modulo $r$ kills the generator, recovering its orientation. Thus all the ratios counted are distinct.

Using $\binom mj\ge(m/j)^j$ gives $m\le jg_z^{1/j}$, also true if $m<j$. Since
$\log z/j=\log Y+O((\log Y)^2/\log z)$, we obtain
$$
m\ll \frac{\log z}{\log Y}Y^{1-\delta_0}.
$$
The [prime number theorem in fixed progressions, Ford, §0](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf#page=8) supplies $\sim Y/(2\log Y)$ primes in the two classes modulo 8. Discarding $1\bmod n$ costs at most $1+Y/n=o(Y/\log Y)$ since $\log Y=O_C(\log n)$ and $z\ge 2n-1$. Dividing the bounds proves the claim, since a short pass implies $w_r^T=1$. The estimate controls a proportion of the eligible list and gives no guarantee for its first member.

## Checks and limits

The [GMP replay](pell_lift.c) evaluates the short lift with the fixed input on **both** sides for every odd $7\le k\le15{,}000$ having prime indices. It uses consecutive real coordinates of the powers as in the [previous verification](pell-lift.md#verification-and-replay). The [checker](check_lift_returns.py) also compares a digest of the indices, bit lengths and residues of $X,Y,F$ modulo $1{,}000{,}000{,}007$ against a separate calculation by direct squaring of coefficient pairs. The pass or fail verdict uses the full integer $F$. The passing indices are

$$
29,\ 41,\ 101,\ 523,\ 1301,\ 13339,\ 28183.
$$

No two belong to the same pair. Thus 230 pairs fail on both sides, seven fail on exactly one side and none pass on both. A pass gives no primality certificate. This fixed-input check has a different scope from the earlier combined H2 calculation through $37{,}190$ and the Lean interval through $11{,}480$.

From the repository root, the first two commands check the formal lemmas and the small examples. The last two repeat the full computation, which takes several minutes.

~~~sh
./lab lean problems/oeis-a267297/LiftReturns.lean
python3 -B problems/oeis-a267297/check_lift_returns.py
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/pell_lift.c $(pkg-config --cflags --libs gmp) -o .local/a267297-lift
python3 -B problems/oeis-a267297/check_lift_returns.py --twins .local/a267297-lift
~~~
