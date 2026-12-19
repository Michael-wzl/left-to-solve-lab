# An integer Pell equation as a test of simultaneous primality

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous board note #2870327](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2868933)

Write $(1+\sqrt2)^n=A_n+P_n\sqrt2$. For odd $k\ge7$ the question is whether $U=P_{2k-1}$ and $V=P_{2k+1}$ can both be prime. By [the index reduction](odd-indices.md) it suffices to take $p=2k-1$ and $t=2k+1$ prime.

The earlier [common-exponent bound](twin-signs.md) is useful when one knows a divisor. Here the input is just the index. **Primality forces an equation over the integers** after a modular power and a choice of representatives. A nonzero discrepancy proves compositeness regardless of the size of the least prime divisor.

* At $k=31{,}065$ both sides fail. A separate search shows that every prime factor on either side exceeds $266{,}842{,}023{,}133{,}185$.
* For a composite $Q=P_n$ at any odd prime index, at most $1/(2n-1)$ of all norm-one inputs pass the strengthened test. This is a worst-case bound for **uniform inputs**. It assigns no probability to the result at a specific base.
* For every fixed $C>1$ and all sufficiently large prime indices, a composite $P_n$ has a witness coming from an auxiliary prime
  $r\le\exp(C\log Q\cdot\log\log\log Q/\log\log Q)$. Those auxiliary primes are chosen **so that they cannot divide $Q$**. The proof gives an asymptotic bound, with no practical starting threshold claimed.

**What remains open.** These results produce a test on each side and prove it has many witnesses if that side is composite. To settle H2 we still need to force a failure on at least one side for every genuine twin pair, without assuming compositeness.

## The short test

Let $n$ be either prime index and $Q=P_n$. In computations write $s^2=2$ and work with pairs of coefficients modulo $Q$, even when 2 is a square. Put

$$
\epsilon=\begin{cases}1&Q\equiv1\bmod8,\\-1&Q\equiv5\bmod8,\end{cases}
\qquad T=Q-\epsilon,\qquad e=T/(2n).
$$

The odd Pell residues give $\epsilon=(2/n)$, where $(2/n)$ is the Legendre symbol. In the quadratic algebra modulo $n$, $(1+s)^n=1+(2/n)s$ by Frobenius. Thus $n\mid T$, and $T$ is even. Take any input $w=u+vs$ with $u^2-2v^2=1\bmod Q$. Compute

$$
w^e=X+Ys\bmod Q.
$$

Choose **the odd representative** $X$ and **the even representative** $Y$ in $[-Q,Q)$. They are unique because $Q$ is odd. Concretely, start with both residues in $[0,Q)$ and subtract $Q$ from each one that has the wrong parity.

**Theorem 1.** If $Q$ is prime, the two representatives satisfy

$$
\boxed{X^2-2Y^2=1\qquad\text{in }\mathbb Z.}
$$

The condition $X^2-2Y^2\equiv1\bmod Q$ holds automatically. The quotient $F=(X^2-2Y^2-1)/Q$ measures the difference. For our numerical examples we use

$$
w=\frac{3+s}{3-s}=\frac{11+6s}{7}.
$$

The denominator is a unit since all prime divisors of an odd-index Pell number are $1\bmod4$. At $k=9$, $n=17$ this gives

$$
Q=1{,}136{,}689,\quad e=33{,}432,\quad
(X,Y)=(245247,-23278),\quad F=51960.
$$

So $P_{17}$ is composite. The same procedure works when the factors are much larger.

### Why the lift works

Set $\alpha=1+s$, $\beta=\alpha^2=3+2s$. In the algebra modulo $Q$ we have

$$
\beta^n=A_n^2=-1,\qquad \operatorname{ord}(\beta)=2n.
$$

Indeed $P_n=0\bmod Q$ and $A_n^2-2P_n^2=-1$. The element $-\beta$ is a nonidentity $n$-th root because its second coordinate is $-2$. Since $n$ is an odd prime it has order $n$. The argument works modulo **every** prime divisor of $Q$ as well.

If $Q$ is prime, the group of norm-one pairs is cyclic of order $T$. In the split case it consists of $(x,x^{-1})$ in the product of two copies of $\mathbb F_Q$. In the inert case it is the kernel of the norm from $\mathbb F_{Q^2}^\times$. Thus $(w^e)^{2n}=1$, and the $2n$ roots are exactly the powers of $\beta$.

Using $\beta^n=-1$, write any such power as $\pm\alpha^{2j}$ with $|j|\le(n-1)/2$. Both integer coordinates have absolute value $<Q$. In fact $P_{n-1}<P_n$ and $A_{n-1}=P_n-P_{n-1}<P_n$, and the coordinates increase for nonnegative exponents. Negative even powers negate the second coordinate. The first is odd, the second even, and the norm is 1. This proves Theorem 1.

Conversely, the integer solutions of norm 1 are $\pm(3+2\sqrt2)^j$. For completeness, change the overall sign to make the real value positive and multiply by a power of $3+2\sqrt2$ to put it in $[1,3+2\sqrt2)$. Its conjugate is its inverse, so its integer real coordinate is in $[1,3)$. Only 1 is possible in the norm equation. This also shows that a solution with $X=-Q$ cannot occur, since $A_{n-1}<P_n<A_{n+1}$ and the index of the real coordinate is even.

It follows even for composite $Q$ that a norm-one pair **lifts exactly if it belongs to the single cyclic subgroup $\langle\beta\rangle$**. This distinguishes a common exponent modulo $Q$ from separate exponents that can disagree across prime factors.

[Lean](PellLift.lean) verifies the forward implication. The theorem `exact_lift` handles any norm-one $2n$-th root with the indicated representatives. The theorem `lift_of_power` supplies that root from the short exponent and two evaluations of the power at $s,-s$ in a field of characteristic $Q$. These evaluations simply express the coefficient calculation. When 2 splits, one evaluation alone would forget a coordinate.

### A base that ordinary powering misses

Take $Q=P_{17}$ again and $w=(31+32s)/(31-32s)$, with norm of the denominator $-1087$. Here

$$
w^T=1\bmod Q,\qquad (X,Y)=(-379565,-209522),\qquad F=49504.
$$

Thus the lift can reject a base even when the full norm-one group exponent test passes. The [small replay](check_pell_lift.py) enumerates all 18,496 inputs satisfying $w^T=1$ for this $Q$, using $Q=137\cdot8297$ just to check the count. Exactly 1,088 lift at the short exponent, and 374 pass the following strengthened test.

## The strengthened test and its bound

Require the short test. Also, for $\ell=2,n$, descend through $T/\ell,T/\ell^2,\ldots$ as long as the exponents are integers. Stop at the first nonidentity power of $w$ and require that pair to lift. If all are the identity there is no extra condition. Primality implies success because the first such power has order $\ell$, hence lies in $\langle\beta\rangle$.

For comparison, strong Lucas tests use a chain of powers of two, and generalizations of Miller's test use specified roots of unity. See [*Average case error estimates of the strong Lucas test*](https://link.springer.com/article/10.1007/s10623-023-01347-w) and [*On the effectiveness of a generalization of Miller's primality theorem*](https://www.sciencedirect.com/science/article/pii/S0885064X10000038). Here the Pell index provides the second prime $\ell=n$, a global root at every factor, and an integer test for the common subgroup.

**Theorem 2.** Write $Q=\prod_{i=1}^h z_i^{f_i}$ with distinct primes $z_i$. In the norm-one group $G$ modulo $Q$ there is a subgroup $H$ containing **all** passing inputs with

$$
[G:H]\ \ge\ (2n)^{h-1}\prod_i z_i^{f_i-1}.
$$

In particular, if $Q$ is composite, at most $1/(2n-1)$ of $G$ passes. If both Pell numbers are composite the fraction of independently chosen input pairs passing on both sides is at most $1/((2p-1)(2t-1))$.

**Proof.** Modulo $z_i$ the group is cyclic of size $m_i=z_i-(2/z_i)$ and $2n\mid m_i$ by the order of $\beta$. Write $G_0$ for the product of those groups. Reduction $G\to G_0$ is onto with kernel of order $\prod z_i^{f_i-1}$. Indeed a lift from $z^j$ to $z^{j+1}$ of $x^2-2y^2=1$ requires just one linear equation in the two correction digits. At least one coefficient $2x,-4y$ is nonzero modulo the odd prime $z$.

The short test implies $w^T=1$ by the converse lift criterion. Since $\gcd(T,Q)=1$, reduction is injective on the subgroup of such points. It remains to show that in $G_0$ the passing points lie in a subgroup of index at least $(2n)^{h-1}$.

Fix $\ell=2$ or $n$. In the $\ell$-primary part of $G_0$ the cyclic factors have orders $\ell^{a_i}$, with $a_i=v_\ell(m_i)\ge1$. Put $b=\min_i a_i$. Let $L_\ell$ be the order-$\ell$ subgroup generated by the image of $\beta^{2n/\ell}$. Every nonidentity element of this line is nonidentity at **every** factor.

For a passing input let $v$ be its projection to this primary part. If it has order $\ell^j>1$, the first nonidentity power in the chain is $v^{\ell^{j-1}}$ raised to a power coprime to $\ell$. It must lie in $L_\ell$, so $v^{\ell^{j-1}}$ does too. Therefore every component has order $\ell^j$ and $j\le b$. Including the identity, all passing projections satisfy

$$
v^{\ell^b}=1,\qquad v^{\ell^{b-1}}\in L_\ell.
$$

These are subgroup conditions. The first cuts the group down to a product of $h$ cyclic groups of order $\ell^b$. On that product the second power map is onto the product of the $h$ order-$\ell$ subgroups. Requiring membership in the one common line has index $\ell^{h-1}$. This argument also handles $\ell^2\mid T$ and higher powers.

Combine the independent restrictions at 2 and $n$, take the preimage in $G$ and intersect with $w^T=1$. Injectivity on this intersection gives the stated index. If $h\ge2$ it is at least $2n$. Otherwise a composite has $f_1\ge2$ and $z_1\ge2n-1$. The prime square $P_7=13^2$ attains the latter bound, with 14 passing points out of 182. This is a control outside the H2 range.

## Witnesses from primes that cannot be factors

A small proportion of passing inputs does not by itself put a witness in a short, explicit list. Here is a deterministic consequence. Throughout this section $n$ is an odd prime tending to infinity, $Q=P_n$, logs are natural and $C>1$ is fixed. Put

$$
Y=\exp\left(C\frac{\log Q\ \log\log\log Q}{\log\log Q}\right).
$$

Call a prime $r$ eligible if $r\equiv1,7\bmod8$ and $r\not\equiv1\bmod n$. An eligible prime **cannot divide** $Q$. Indeed the prime divisor law requires $z\equiv1\bmod4$, and in the split case $n\mid z-1$.

For each eligible prime choose one $\pi_r=a+b\sqrt2$ of norm $-r$. To see existence, choose $d^2\equiv2\bmod r$ and take $0\le i,j\le\lfloor\sqrt r\rfloor$. Two pairs have the same $i+dj\bmod r$. Their nonzero difference $(a,b)$ gives a nonzero multiple $a^2-2b^2$ of $r$ strictly between $-2r$ and $r$, hence $-r$. Test the point

$$
w_r=\pi_r/\overline{\pi_r}\pmod Q.
$$

Its inverse comes from the conjugate choice. No search for a factor of the modulus is involved.

**Theorem 3.** For all sufficiently large $n$, if $Q$ is composite, some eligible prime $r\le Y$ gives a failure of the strengthened test. Any one choice of $\pi_r$ per prime as above suffices.

In particular the auxiliary prime bound is $Q^{o(1)}$. This is still large compared with a power of the bit length. At a twin pair of sufficiently large indices, simultaneous primality is equivalent to passing both finite lists. The point of the bound is that it includes composites having **no** prime divisor up to $Y$.

### Proof

Write $L=\log Q$. Since $Q\asymp(1+\sqrt2)^n$, we have $n\asymp L$. If all the prescribed inputs pass and $Q$ is composite, they generate a subgroup of size $O(Q/L)$ by Theorem 2. Indeed

$$
|G|=Q\prod_{z\mid Q,\ z\ {\rm prime}}(1-(2/z)/z)\le Q\exp\left(\sum_{z\mid Q,\ z\ {\rm prime}}1/z\right)=(1+o(1))Q
$$

as every $z\ge2n-1$ and there are $O(L/\log n)$ such primes. The subgroup $H$ in Theorem 2 also contains $\alpha/\bar\alpha=-\beta$. This point passes since it is already in the order-$2n$ subgroup and $2n\mid T$. We will show that the number of points generated by the $w_r$ and $-\beta$, divided by $Q/L$, tends to infinity.

**Distinct products give distinct points.** Put $x=Q/16$. Take a squarefree integer $d\le x$ made up of eligible primes $\le Y$. At each prime choose either $\pi_r$ or its conjugate and multiply the chosen factors to give $\gamma$. The ratio $\gamma/\bar\gamma$ belongs to the generated subgroup. Multiply $\gamma$ by an integer power of $\alpha$ so that for the real embedding $\sqrt2>0$ the adjusted element $\theta$ satisfies

$$
\sqrt d\le|\theta|<\alpha\sqrt d,\qquad |\bar\theta|\le\sqrt d.
$$

This only multiplies the ratio by a power of $-\beta$. Fix the choices of generators once, so this gives one point per oriented product.

If two such points agree modulo $Q$, then $\theta_1\bar\theta_2-\bar\theta_1\theta_2$ is an integer multiple of $Q\sqrt2$. Its absolute value is at most $2\alpha x<Q\sqrt2$, so it vanishes. Thus the two elements are rational multiples of one another. Their coefficient pairs are primitive since the absolute norms are squarefree, hence they agree up to sign. This recovers $d$. At each $r\mid d$ the two evaluations $\sqrt2\mapsto\pm d_r$ for $d_r^2=2\bmod r$ distinguish the orientation. Exactly one evaluation kills $\pi_r$, the other kills its conjugate, and all the other factors and the balancing unit are invertible at $r$. This proves injectivity.

**Counting enough products.** Fix $0<\eta<1/4$ so that $C(1-2\eta)>1$. We use the [prime number theorem and Mertens estimates for fixed progressions, Ford, §0](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf#page=8) only for modulus 8. The exclusion $r\equiv1\bmod n$ costs at most $(1+\log Y)/n=o(1)$ in the sum of reciprocals through $Y$. On any interval $(t/2,t]$ used below it removes at most $1+t/n=o(t/\log t)$ integers, since $\log Y=o(n)$ and $t\ge Y^\eta$.

Start with oriented squarefree products $a\le Y^{\eta/2}$ of eligible primes. Their total weight, counting each orientation with weight $1/a$, is $\gg_\eta\log Y$. To verify this take eligible primes through $Z=Y^{\eta/16}$. Allow either orientation or omission, so the total weight is

$$
\prod_{r\le Z,\ r\ {\rm eligible}}(1+2/r)\asymp\log Z.
$$

Under the normalized weights the expectation of $\log a$ is $\sum 2\log r/(r+2)\le (2+o(1))\log Z$ by the prime number theorem, even summing over all primes. A positive fraction of the weight therefore has $a\le Z^8=Y^{\eta/2}$.

Starting from each such $a$, append distinct eligible primes from $(Y^{1-2\eta},Y^{1-\eta}]$ in order until the running product $b$ first reaches $x/Y$. At each step the available sum of reciprocals is bounded below by a constant $c_\eta\in(0,1)$. Indeed before deleting used primes it tends to $\tfrac12\log((1-\eta)/(1-2\eta))$, and the number of steps is at most

$$
J=\left\lceil\frac{\log x}{(1-2\eta)\log Y}\right\rceil+1.
$$

Removing $J$ possible primes from this range costs $o(1)$. Fix one orientation on all appended primes. By induction on depth, retaining paths that have already stopped, the sum of $1/b$ over the ordered terminal paths from $a$ is at least $c_\eta^J/a$.

At the stopping point $Y^\eta\le t=x/b\le Y$. Append one final unused eligible prime in $(t/2,t]$. There are $\gg t/\log Y$ choices by the preceding interval estimate, even after deleting used primes. This last prime is larger than $Y^{\eta/2}$ for large $Y$, so the initial product $a$ is recoverable from the result. The ordering of all appended primes, including the final one, costs at most $(J+1)!$ in multiplicity. Thus the number of distinct oriented products is

$$
\gg_\eta \frac{x}{\log Y}\cdot(\log Y)\cdot\frac{c_\eta^J}{(J+1)!}
\ \ge\ \frac{Q}{L^{\,1/(C(1-2\eta))+o(1)}}.
$$

Here $J\sim \log L/(C(1-2\eta)\log\log L)$ and $\log((J+1)!)\le(J+1)\log(J+1)$. The exponent of $L$ is strictly below 1 in the limit, contradicting the subgroup bound. This proves Theorem 3.

## Six cases beyond the previous calculation

The first six [remaining indices](remaining-k.txt#L33) after the [previous check](twin-signs.md#direct-check-on-genuine-twins) were $31065,31149,33375,33789,36045,36051$. The single input $(11+6s)/7$ fails the short test at all six lower neighbours. We also tested the upper neighbour at the first index. Here $F$ is computed **exactly** and only then reduced for display.

| $k$ | $n$ | Bits of $P_n$ | $F\bmod 1{,}000{,}000{,}007$ |
| ---: | ---: | ---: | ---: |
| 31,065 | 62,129 | 78,999 | 281,035,765 |
| 31,065 | 62,131 | 79,002 | 545,061,217 |
| 31,149 | 62,297 | 79,213 | 333,556,017 |
| 33,375 | 66,749 | 84,874 | 694,349,564 |
| 33,789 | 67,577 | 85,927 | 182,538,822 |
| 36,045 | 72,089 | 91,664 | 279,630,692 |
| 36,051 | 72,101 | 91,679 | 129,486,947 |

This leaves [1,600 cases starting at 37,191](remaining-k.txt#L39) through one million under the combined checks. Thus H2 holds computationally through $k=37{,}190$. The interval proved in Lean still ends at $11{,}480$. Neither limit describes the extent of historical searches for individual Pell primes.

**How large are the factors?** A separate run of the [earlier sieve](scan_factors.c) found no prime divisor $z=mn\pm1$ on **either** side for $1\le m\le 2^{32}$ at $k=31065,31149,36045,36051$. Every prime divisor there exceeds $2^{32}n+1$ by the [prime-index divisor law](multiplier-tests.md). At the first lower index this cutoff is $266{,}842{,}023{,}133{,}185$. The power calculation needs no such search. A separate search did find divisors in this range for $k=33375,33789$.

## Verification and replay

* [PellLift.lean](PellLift.lean) proves `exact_lift` and `lift_of_power` in the pinned Lean environment. The group bounds, small-witness theorem and large numerical checks are separate from those formal proofs.
* [The reference code](check_pell_lift.py) uses direct multiplication of pairs, checks the example at 1087, enumerates the small examples, and includes $n=13$ where $n^2\mid T$.
* [The GMP calculation](pell_lift.c) uses a different recurrence. If $c_j$ is the real coordinate of $w^j$, then $c_{2j}=2c_j^2-1$ and $c_{2j+1}=2c_j c_{j+1}-11/7$. Recover $Y$ from $12Y=7c_{e+1}-11c_e\bmod Q$. The code checks the full integer discrepancy and divides it exactly by $Q$. The expected fingerprints in the reference code were obtained independently by squaring coefficient pairs directly.

From the repository root, run the first two commands for the formal result and small checks. The remaining commands use GMP and the separate sieve for the large examples.

~~~sh
./lab lean problems/oeis-a267297/PellLift.lean
python3 -B problems/oeis-a267297/check_pell_lift.py
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/pell_lift.c $(pkg-config --cflags --libs gmp) -o .local/a267297-lift
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/scan_factors.c -o .local/a267297-scan
python3 -B problems/oeis-a267297/check_pell_lift.py --powers .local/a267297-lift --scan .local/a267297-scan
~~~

The two optional arguments work independently. The scan checks all candidates through multiplier 1,024 directly, then uses the compiled sieve. It is only needed for the lower bounds on the prime factors.
