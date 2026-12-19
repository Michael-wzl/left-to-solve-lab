# Predicting the exact Pell unit using arithmetic modulo $n^2$

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous note on actual returns, #2874879](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2873611)

The [short test](pell-lift.md) asks whether one modular power lands anywhere among $2n$ Pell units. For the input of norm 7, **we can name the unit in advance**, apart from one exceptional identity case. Two powers modulo $n^2$ suffice to predict it. Deciding whether the power actually lands there still requires work.

The proof also controls every earlier return. A disagreement at just one prime divisor of $P_n$ can force $n$ to divide the first return time, even when the return time at that divisor is 1. The argument puts no upper bound on the divisor. No divisor is needed to compute the prediction or compare it with the full power.

**R1.H2 remains open.** We do not know how to force a disagreement at one of the two indices for every twin pair. If $P_n$ is prime the prediction always succeeds.

## The prediction

Let $n\ge5$ be prime, $n\ne7$. Write
$$
s=\sqrt2,\quad \alpha=1+s,\quad \alpha^j=A_j+P_j s,\quad
\beta=\alpha^2,\quad\delta=-\beta,\quad
\gamma=3+s,\quad w=\gamma/\bar\gamma.
$$
Put $Q=P_n$, $\epsilon=(2/n)$, $T=Q-\epsilon$ and $e=T/(2n)$. The exponent is integral since $P_n\equiv\epsilon\bmod n$. We have $Q\equiv 1\bmod 7$ by $\alpha^6\equiv1\bmod 7$ and $n\equiv\pm1\bmod 6$. The powers are in the coefficient algebra with $s^2=2$ over $\mathbb Z/Q\mathbb Z$. As [before](lift-returns.md), $\delta$ has order $n$ modulo $Q$ and modulo each prime factor, and $\langle\beta\rangle=\{\pm\delta^j\}$. A return is an $a>0$ with $w^a\in\langle\beta\rangle$. Write $r_n$ for the first such $a$.

Take a second quadratic field with $t^2=-3$, and put $\pi=2+t$. Compute
$$
\begin{aligned}
 (3+s)^{n^2-1}&\equiv1+n(x+ys) \pmod{n^2},\\
 (2+t)^{n^2-1}&\equiv1+n(u+vt) \pmod{n^2},\\
 C&=y-3v\pmod n,\qquad j=\epsilon C/2\pmod n.
\end{aligned}
$$
The two quotients exist since the residue field degrees divide 2 and both norms are 7. All divisions in the formula for $j$ take place in $\mathbb F_n$.

**Theorem 1.** Every return $w^a=\pm\delta^h\bmod Q$ satisfies
$$
\boxed{h e\equiv a j\pmod n.} \tag{1}
$$
If $n\nmid e$, the short lift passes **if and only if**
$$
\boxed{w^e\equiv\delta^j\pmod Q.} \tag{2}
$$
If $n\mid e$, the short lift passes exactly when $w^e$ is either $\delta^j$ or 1. The [strengthened lift](pell-lift.md#the-strengthened-test-and-its-bound) always requires (2), including when $n\mid e$.

For example, $n=29$ gives $C=18$, $\epsilon=-1$ and $j=20$. The full power equals $\delta^{20}$. At $n=31$ the formula gives $C=22$ and $j=11$. Here $31\mid e$, and the power is neither $\delta^{11}$ nor 1. Thus the short lift fails at 31. At $n=13$ the same divisibility exception occurs and the lift succeeds with $j=3$.

### The pair and the first return

If $n\nmid e$, put $b_n=j/e\bmod n$. Equation (1) gives the exact equivalence
$$
w^a\in\langle\beta\rangle \quad\Longleftrightarrow\quad
(w\delta^{-b_n})^a\in\{1,-1\}\pmod Q.
$$
Thus $r_n$ is the order of this specified element modulo the two **global** signs. In a composite modulus, signs chosen separately at each factor would give a weaker condition.

For odd $k\ge7$ with $p=2k-1$ and $q=2k+1$ prime, assume $n\nmid e_n$ on both sides. Take the unique $B\bmod pq$ congruent to $b_p,b_q$ at the respective indices. A single element $W=w\delta^{-B}$ now works for both. Simultaneous passage is equivalent to
$$
W^{e_p}=1\bmod P_p,\qquad W^{e_q}=1\bmod P_q.
$$
The two exponents have [gcd 3](lift-returns.md#the-common-divisor-is-at-most-three). The CRT construction always gives $B$ and creates no contradiction by itself.

## A discrepancy at one divisor forces a factor in every return

For a prime $z\mid Q$, define
$$
\sigma_z=(2/z),\quad m_z=(z-\sigma_z)/(2n),\qquad
w^{2m_z}=\delta^{c_z}\pmod z,\quad c_z\in\mathbb F_n .
$$
These definitions work because the norm-one group at $z$ is cyclic of order $z-\sigma_z$ and $\beta$ has order $2n$. In formulas summing over $z$, repeat it according to its multiplicity in $Q$.

**Theorem 2.** If for any one $z$ we have
$$
\boxed{w^{2m_z(e\bmod n)}\ne\delta^{\,\epsilon C m_z\bmod n}\pmod z,} \tag{3}
$$
then $n\mid r_n$. This excludes a short pass if $n\nmid e$. Even when $n\mid e$, (3) excludes a strengthened pass by (2). The comparison uses only powers, with no need to find $c_z$.

**Example.** At $k=9$ the upper index is 19. The prime $z=37$ divides $P_{19}$ and $m_z=1$, so the previous local return test passes for every input. But $C=13$, $e\equiv1\bmod19$ and $w^2=\delta^{12}\bmod37$. The required power is $\delta^6$. Consequently **19 divides every full return**, although the first local return at 37 is 1. At the lower index 17, $z=137$ gives $c_z=5$, $e\equiv10$, $m_z=4$, $C=11$. The two exponents in (3) are 16 and 10 modulo 17. Both sides fail.

**Exact criterion for the factor $n$.** When $n\nmid e$, set $d_z=v_n(z-\sigma_z)$. Then
$$
n\mid r_n\quad\Longleftrightarrow\quad
\exists z\mid Q\text{ prime},\quad
(w\delta^{-b_n})^{(z-\sigma_z)/n^{d_z}}\ne 1\bmod z. \tag{4}
$$
Indeed, quotienting by the two signs does not affect divisibility of an order by the odd prime $n$. The kernel of reduction from a prime power $z^f$ to $z$ has order a power of $z\ne n$. The Chinese remainder theorem now gives (4). Test (3) already detects the discrepancy when $d_z=1$. The full depth in (4) matters when $d_z>1$. A [separate counting argument](norm-seven-candidates.md) measures this extra condition on candidate primes of unrestricted size.

## Proof of the return statements

The key arithmetic input, proved in the next section, is the following identity for **every** such $n$, without a primality assumption on $Q$.
$$
\boxed{\sum_{z\mid Q}\sigma_z c_z=C\pmod n.} \tag{5}
$$
Here and below multiplicities count. A second sum is elementary. Since $\prod\sigma_z=(2/Q)=\epsilon$ by the Pell residues modulo 8,
$$
1+2n\epsilon e=\epsilon Q=\prod_z (1+2n\sigma_z m_z).
$$
Reducing modulo $n^2$ gives $\sum_z\sigma_z m_z=\epsilon e\bmod n$.

If $w^a=\pm\delta^h$, compare $(w^{2m_z})^a$ and $(w^a)^{2m_z}$. This gives $a c_z=2hm_z\bmod n$. Sum with the signs, obtaining $a C=2h\epsilon e$, which proves (1). Eliminate $h$ to get $a(e c_z-\epsilon C m_z)=0\bmod n$ for every $z$. This proves Theorem 2.

### Why the sign is positive

For a short pass, $w^{T/2}=\pm1$ is a common sign. Let $D_z=z-\sigma_z$. In the local group,
$$
 w^{D_z/2}=(7/z).
$$
For split $z$ this follows from $w=\gamma^2/7$ in either coordinate. For inert $z$, $\gamma^{z+1}=7$ gives the same result.

Suppose the common sign were negative. Write $d=v_2(T)$. At every $z$ the order of $w$ would have 2-adic valuation exactly $d$, so $2^d\mid D_z$, and $(7/z)=-1$ precisely when $v_2(D_z)=d$. Expanding $\epsilon Q=\prod_z(1+\sigma_z D_z)$ modulo $2^{d+1}$ shows there are an odd number of such factors. But their product of symbols is $(7/Q)=(Q/7)=1$, since $Q\equiv1\bmod4$ and $Q\equiv1\bmod7$. This contradiction proves $w^{T/2}=1$. Hence $w^e$ is in $\langle\delta\rangle$, fixing the sign in (2).

### When division by the exponent is impossible

Equation (1) proves the prediction for $n\nmid e$. For the remaining case write $2e=n^d R$ with $n\nmid R$. Suppose
$$
 w^{2e/L}=\delta^J,\quad J\ne0\bmod n,\quad L\mid n^d .
$$
Set $a_0=n^d/L$. At each $z$ the element $w^{a_0R}$ has order $n$, so $a_0\mid 2m_z$. Comparing powers gives
$$
c_z R=J(2m_z/a_0)\pmod n.
$$
In the signed product for $\epsilon Q$ all nonconstant terms in the individual factors are divisible by $na_0$. Expand modulo $n^2a_0$ and divide by $na_0$. We get $\sum_z\sigma_z(2m_z/a_0)=\epsilon L R\bmod n$. Consequently $C=\epsilon L J$ after cancelling $R$.

For a short pass with $w^e\ne1$, the positive sign just proved gives $w^{2e}\ne1$ and we may take $L=1$. This proves (2) in that case. If $w^e=1$, the short test passes automatically. For the strengthened test, the first nonidentity in the descent through $T/n,T/n^2,\ldots$ must have order $n$ and belong to $\langle\beta\rangle$. It then has the displayed form with $n\mid L$, forcing $C=0$. If the entire descent gives 1, the order of $w$ is prime to $n$ and each $c_z$ vanishes. Thus in both strengthened cases $j=0$, as required.

## Why norm 7 gives the sum of characters

Take a primitive $n$th root of unity $\zeta$ and use the same $\zeta$ in both fields below. Write $(a/b)_n$ for the $n$th power residue symbol with denominator ideal $(b)$. At a prime $\mathfrak p\nmid na$ it is the root of unity reducing to $a^{(N\mathfrak p-1)/n}$. We use [Sharifi, Algebraic Number Theory, §10.10, especially Theorem 10.10.8](https://www.math.ucla.edu/~sharifi/notes/algnum-ch10.html) and the local symbol convention of [§9.3, Proposition 9.3.4](https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html).

### 1. Read the Pell factors as one symbol

Let $K=\mathbb Q(s)$, $F=K(\zeta)$ and $D=\delta-\zeta$. Here $K$ and $\mathbb Q(\zeta)$ are disjoint since $n$ is odd and $K$ ramifies at 2. We have
$$
N_{F/K}D=\Phi_n(\delta)=\bar\alpha^{1-n}P_n.
$$
In fact $\mathcal O_F/(D)=\mathcal O_K/(P_n)$ by substituting $\zeta=\delta$. We use $\mathcal O_F=\mathcal O_K[\zeta]$, which follows from coprime discriminants. Equivalently, at each prime of $K$ over $z\mid Q$ there is a unique prime in $(D)$ given by $\zeta\mapsto\delta$. This root is simple since $z\ne n$, and the relative norm gives the multiplicity.

If $z$ splits in $K$, the two symbols of $\gamma$ together contribute $\zeta^{c_z}$. To see this, identify both residue fields with $\mathbb F_z$. The two evaluations of $\delta$ are inverse, so their exponents **add** when taking the quotient of the two evaluations of $\gamma^{(z-1)/n}$. That quotient is $w^{(z-1)/n}$. If $z$ is inert, the single residue field has size $z^2$ and
$$
\gamma^{(z^2-1)/n}=(\bar\gamma/\gamma)^{(z+1)/n}=\delta^{-c_z}.
$$
It follows that
$$
(\gamma/D)_n=\zeta^{\sum_z\sigma_z c_z}. \tag{6}
$$

### 2. Cancel the symbol at 7 using a sixth root of unity

Set $K'=\mathbb Q(t)$, $\xi=(1+t)/2$, $F'=K'(\zeta)$ and $D'=\xi-\zeta$. The same disjointness holds since $n\ne3$. The element $\xi$ is a primitive sixth root. As $n\equiv\pm1\bmod6$, the relative norm
$$
\Phi_n(\xi)=(\xi^n-1)/(\xi-1)
$$
is a unit, so $(\pi/D')_n=1$.

The choice of 7 is forced by this comparison. The Pell ratio solves $X^2+6X+1=0$ and a primitive sixth root solves $X^2-X+1=0$. The difference is $7X$, so their reductions can coincide only above 7. At $(\gamma)$ we have $s=-3\bmod7$ and $\delta=3\bmod7$. At $(\pi)$ we have $t=-2\bmod7$ and $\xi=3\bmod7$. Both quotients by these norm-7 elements, after adjoining $\zeta$, are $\mathbb F_7[X]/(\Phi_n(X))$ with $\zeta$ represented by $X$. Both $D$ and $D'$ reduce to $3-X$. The factors are unramified and $3$ has order 6 modulo 7, so the symbols exist and
$$
(D/\gamma)_n=(D'/\pi)_n. \tag{7}
$$
A generic prime norm $7\bmod8$ need not admit this substitution by a sixth root. The [other inputs](prime-inputs.md) do not give this calculation.

### 3. Compute the reciprocity correction

We give the local details to fix the sign and cover both split and inert $n$. Let $H$ denote either quadratic field, with $x_0=\gamma$ or $\pi$ and $d=\delta$ or $\xi$, respectively. Both $x_0$ and $d-1$ are units at $n$. Write
$$
q(x_0)=\frac{x_0^{n^2-1}-1}{n}\bmod n,\qquad b=(1-d)^{-1}.
$$
With $[u,v]_{\mathfrak p}$ the local norm residue symbol, in the convention that a uniformizer in the second entry acts by arithmetic Frobenius on unramified extensions, we claim
$$
\prod_{\mathfrak p\mid n}[x_0,d-\zeta]_{\mathfrak p}
=\zeta^{\operatorname{Tr}_{H/\mathbb Q}(bq(x_0))\bmod n}. \tag{8}
$$

For each completion of $H(\zeta)$ above $n$, put $\lambda=\zeta-1$, a uniformizer, and $U_i=1+\lambda^i\mathcal O$. The valuation of $n$ is $n-1$ since $H$ is unramified at $n$. Every element of $U_{n+1}$ is an $n$th power. Indeed, at depths $i\ge2$ the leading term of $(1+y)^n-1$ for $v(y)=i$ is $ny$ of valuation $i+n-1$. Lifting one digit at a time gives the assertion by completeness.

Here are the two symbol computations used below. For $X,Y$ of positive valuation, $X\ne0$, bilinearity and the Steinberg relation $[u,1-u]=1$ give
$$
[1+X,1+Y]=[1+XY/(1+X),-X(1+Y)]^{-1}.
$$
This follows by expanding $[1+X+XY,-X(1+Y)]=1$. Hence $[U_i,U_j]=1$ for $i+j\ge n+1$. In particular $[U_n,\mathcal O^\times]=1$ since the residue unit group has order prime to $n$. If $v(X)=1$ and $v(Y)\ge n-1$, the right side only depends on $XY\bmod\lambda^{n+1}$. Its second entry can be replaced by $\lambda$ and the first by $1+XY$.

Any unit from $H$ is, up to an $n$th power, in $U_{n-1}$ by taking the power $1-n^2$. In particular $x_0$ can be replaced by $1-nq(x_0)$ modulo $U_{n+1}$ and $n$th powers. In
$$
d-\zeta=(d-1)(1+b\lambda)
$$
the first factor pairs trivially with $x_0$. Choose a nonzero integral $\eta\in\mathcal O_H$ with $\eta\equiv1-nbq(x_0)\bmod n^2$. Moving the unit $b$ between the two entries by the preceding computation and skew symmetry gives
$$
[x_0,d-\zeta]_{\mathfrak p}=[\eta,\zeta]_{\mathfrak p}.
$$

Finally, global reciprocity identifies the product of $[\eta,\zeta]$ over $n$ with $(\zeta/\eta)_n$. For each prime away from $n$ the residue field size is 1 modulo $n$, so multiplication of norms gives
$$
(\zeta/\eta)_n=\zeta^{(N_{H(\zeta)/\mathbb Q}\eta-1)/n}.
$$
The absolute norm is $(N_{H/\mathbb Q}\eta)^{n-1}$ and $N_{H/\mathbb Q}\eta\equiv1-n\operatorname{Tr}(bq(x_0))\bmod n^2$. This proves (8).

### 4. Subtract the two traces

By higher reciprocity, $(x_0/(d-\zeta))_n$ equals $((d-\zeta)/x_0)_n$ times the **inverse** of (8). There are no real places after adjoining $\zeta$. Use (7) and the unit $D'$ to get
$$
(\gamma/D)_n=
\zeta^{\operatorname{Tr}_{K'/\mathbb Q}(\xi q(\pi))-
       \operatorname{Tr}_{K/\mathbb Q}((2-s)q(\gamma)/4)} .
$$
Indeed $1/(1-\xi)=\xi$ and $1/(1-\delta)=(2-s)/4$. The traces are $u-3v$ and $x-y$. Taking norms in the two defining powers shows $2u=2x\bmod n$ because $N\pi=N\gamma=7$. The difference is exactly $y-3v=C$. Comparing with (6) proves (5). No analytic hypothesis is used.


## Checks against actual powers

[NormSeven.lean](NormSeven.lean) checks the common-root calculation, the cross-multiplication for local powers, the first-order product and weighted sum, the forced exponent after division by a unit, the correction of a return by $\delta^{-b_n}$ and the implication from a discrepancy to divisibility. It takes the symbol sum and the relevant group and factorization hypotheses as inputs. The proof of (5), the sign argument, the reduction of the exceptional descent to those hypotheses and the [candidate counts](norm-seven-candidates.md) are written mathematics. The independent numerical checks below do not establish the general reciprocity identity.

The [Python verifier](check_norm_seven.py) computes both quadratic quotients twice. The second method uses the recurrence with trace $2a$ and norm 7 for $a+\sqrt D$. If $\tau$ is the identity or conjugation according as $D$ is a square or nonsquare modulo $n$, then $x_0^n\equiv\tau(x_0)\bmod n$. Raising both sides to the $n$th power gives $x_0^{n^2}\equiv\tau(x_0^n)\bmod n^2$. This allows a separate check using the exponent $n$.

* Over 11 complete small factorizations, the signed sums in (5) agree with the predicted values. Full powers at 18 passing and 8 failing indices give the indicated verdicts.
* For all 7,369 genuine $k\le10^6$, both $C$ values are nonzero. Of the 14,738 indices, only 31 divides its $e$. These are finite observations.
* In the [earlier sample](period-counts.md#checks-on-the-actual-input) of 10,761 triples $(k,n,z)$ with $m_z\le2^{22}$, **every triple satisfies the discrepancy (3)**. There are 5,700 distinct $k$ here. Of the 2,613 triples that passed the old local period check, 538 give the wrong sign after raising $w^e$ to $n$, and 2,073 give a different power of $\delta$ from the prediction. Two give the identity at $n=31$. For that index a separate full-power check rules out the identity alternative. All these triples already supplied proper divisors. They measure what the norm-7 test detects.

### Twelve further pairs

The [previous combined calculation](pell-lift.md#verification-and-replay) left 1,600 cases starting at 37,191. At the first twelve, $w^e$ on the **lower** side differs from $\delta^j$ and also fails the original integer lift. No divisor was supplied to either power calculation. Here $F=(X^2-2Y^2-1)/Q$ uses the original odd and even representatives. The last column reports a separate divisor search.

| $k$ | Lower $n$ | $C$ | Predicted $j$ | $F\bmod 1\,000\,000\,007$ | Both sides clear through multiplier $2^{32}$ |
|---:|---:|---:|---:|---:|:---:|
| 37191 | 74381 | 33581 | 20400 | 257248588 | No |
| 37605 | 75209 | 35488 | 17744 | 613557206 | Yes |
| 37695 | 75389 | 4674 | 73052 | 459864617 | No |
| 38271 | 76541 | 43317 | 16612 | 883944594 | Yes |
| 39951 | 79901 | 78558 | 40622 | 933383597 | No |
| 40389 | 80777 | 6829 | 43803 | 335607152 | Yes |
| 41109 | 82217 | 81689 | 81953 | 530935228 | No |
| 41235 | 82469 | 62733 | 9868 | 455283719 | Yes |
| 41265 | 82529 | 59634 | 29817 | 296882419 | No |
| 41445 | 82889 | 11950 | 5975 | 199084806 | Yes |
| 41781 | 83561 | 50172 | 25086 | 99631898 | Yes |
| 42261 | 84521 | 8768 | 4384 | 402341668 | Yes |

A prime divisor satisfies $z=M n\pm1$ with $M=2m_z$. For the seven rows marked Yes, both neighbours have no prime divisor with $M\le2^{32}$. Thus every prime divisor of either neighbour exceeds **323,020,195,364,865** in these seven pairs, using the smallest $n=75209$. The five other rows had hits in that range. The multiplier cutoff is separate from the $m_z$ cutoff in the earlier sample.

[The GMP code](pell_lift.c) computes $w^e$ by traces and compares both full coordinates to $\delta^j$, using the Pell recurrence to build the target. It also checks the full integer discrepancy. A second computation by direct squaring of both coordinates reproduced the twelve failures. The verifier checks fingerprints of $X,Y,F$ from the latter calculation. The decisions use unreduced integers before taking the displayed fingerprints.

### Coverage using only the norm-7 test

For each of the 5,703 pairs with [stored divisors](million-coverage.md), we checked (3) at one specified prime. This forces $n\mid r_n$ in every case. For 5,702 of them this excludes the short lift immediately. The remaining case is $k=15$, handled by the direct test at 31. Among the other pairs, full powers exclude the first 78, including the twelve above.

In total the fixed norm-7 input detects **5,781 genuine pairs through one million**, including all 523 through $k=42\,428$. This leaves [1,588 unresolved pairs starting at 42,429](remaining-k.txt#L51). These have not been established to pass. The computational endpoint for the fixed lift was previously [15,000](lift-returns.md#checks-and-limits). The consecutive Lean proof for H2 still ends at $11\,480$. These are lab coverage figures, separate from the [historical search limits for individual Pell primes](https://mathworld.wolfram.com/IntegerSequencePrimes.html).

The [78 full-power records](norm-seven-powers.txt) give $n$, the bit length of $P_n$, the three fingerprints $X,Y,F$ modulo $10^9+7$, the integer lift verdict, $j$ and the comparison with $\delta^j$. All 78 were recomputed. The first 35 agreed with the prior small-range run, and the six immediately before the new twelve agreed with the earlier large checks. The records alone are diagnostics. The replay below recomputes the integer powers.

### Replay

From the repository root, the first two commands check the formal steps, small controls, index calculations and all 5,703 stored divisor witnesses. The power replay covers all 78 further pairs. Omitting `--coverage` on that step selects just the last twelve. The final two commands rebuild the local sample and the seven two-sided lower bounds. The long runs use one core per command.

~~~sh
./lab lean problems/oeis-a267297/NormSeven.lean
python3 -B problems/oeis-a267297/check_norm_seven.py --coverage
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/pell_lift.c $(pkg-config --cflags --libs gmp) -o .local/norm-seven
python3 -B problems/oeis-a267297/check_norm_seven.py --coverage --powers .local/norm-seven
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/scan_factors.c -o .local/norm-seven-scan
python3 -B problems/oeis-a267297/check_norm_seven.py --scan .local/norm-seven-scan --rough .local/norm-seven-scan
~~~

## Remaining question

For each ordinary pair where $n\nmid e$ on both sides, equation (4) specifies exactly what would force $n$ into a return time. The unresolved step is to prove such a discrepancy on at least one side, or find an independent obstruction if the two required powers agree at every prime. At a prime $Q$ the one term in (5) already gives the right character. Consequently neither the character sum nor the density of candidate primes by itself can rule out two prime Pell numbers.
