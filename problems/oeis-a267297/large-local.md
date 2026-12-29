# Large local orders and prime powers in Pell periods

December 29, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Long periods on the board, #3334292](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3331347)

**The universal implication remains open.** A large local order may contain a large prime power, or it may be a product of many smaller ones. We obtain a restriction in the first case, even if every prime divisor has a large local order. The proof turns a factorization of $P_n$ into two constraints on rational approximations to $W/D$, which lies close to $\pm1/\sqrt2$.

* On either side, if the half power passes and the Pell number $Q$ is composite, every prime power in either period is less than $4Q^{17/54}$. The previous [cube-root bound](period-counts.md#a-bound-using-the-full-return-time) concerned only the split side and had exponent $1/3$. Here the exponent decreases by $1/54$ under the additional compositeness hypothesis.
* The direction matters. Under the half power, exceeding our bound **forces primality** and hence the smaller ratio at that index. [A test with a reduced exponent](#testing-the-ratio-with-a-reduced-exponent) distinguishes the two ratios without first assuming compositeness.
* We verify examples with **every** local period exceeding the index on both sides, including $k=75$ in Lean. We also make four new computational exclusions. [Examples and verification](#examples-with-every-local-period-large)

## Notation

Take odd $k\ge7$ with both $2k\pm1$ prime. Then $k=3u$ for odd $u\ge3$. Write
$$
 n=2k+\eta,\quad \eta\in\{-1,1\},\qquad
 \alpha=1+\sqrt2,\quad \alpha^j=A_j+P_j\sqrt2,
 \qquad Q=P_n,\quad \epsilon=(2/n),\quad e=\frac{Q-\epsilon}{2n}.
$$
Use $w=(11+6\sqrt2)/7$ and $\delta=-\beta=-\alpha^2$. The periods and half power in the quadratic ring modulo $Q$ are
$$
 r_n=\min\{a>0:w^a\in\langle\beta\rangle\},\qquad
 s_n=\min\{a>0:w^{na}=\pm1\},\qquad
 \text{(H)}\quad w^{ne}=1.
$$
The sign in $s_n$ is global. At a prime $z\mid Q$ the unsigned local order of $w^n$ is denoted by $t_z$. The local period modulo signs is the order of $w^{2n}$ at $z$.

We use the following [elementary facts](period-gap.md#two-prime-divisors-suffice). The norm-one group modulo $z$ is cyclic of order $z-(2/z)$. The element $\beta$ has order $2n$ there, and $\delta$ has order $n$. In particular $z\ge2n-1$. Modulo $Q$ the ratio $r_n/s_n$ is 1 or $n$. It is 1 for prime $Q$, and then (H) also holds by the [local norm formula](norm-seven.md#why-the-sign-is-positive). A proof of the requested implication would in particular have to exclude two prime Pell numbers.

## A bound for proper factors

Put $a=A_u$, $b=P_u$ and
$$
 D=4a^2+2+\epsilon,\quad W=4\eta ab,\quad U=(\epsilon D-3+\epsilon W)/2.
$$
The two values of $D$ differ by 2. We will use that $D$ is odd, $D\ge197$ and $U$ is an integer.

**Theorem 1.** For every proper divisor $1<z<Q$ and either sign $\sigma$,
$$
 \boxed{\gcd(D,z-\sigma)<2D^{17/18}.} \tag{1}
$$
This statement uses no half power, order or primality assumption on the divisor $z$. It applies to any factorization of $Q$ into two nontrivial factors.

**Pell identities.** Since $2b^2=a^2+1$, we have $A_k=a(4a^2+3)$ and $P_k=b(4a^2+1)$. Substitute into $Q=2A_k^2+1+2\eta A_kP_k$ to get
$$
 2W^2-D^2=-2\epsilon D-3,\qquad
 2(Q-\epsilon)=D\big[D(D-3\epsilon)+W(D-2\epsilon)\big].
$$
Consequently
$$
 \epsilon Q=1+D(DU-W),\qquad |2W^2-D^2|\le3D,\qquad
 |W|\le5D/7,\qquad Q<D^3<8Q . \tag{2}
$$
For the third bound use $2W^2\le D^2+2D$. For the last two strict inequalities bound the expression in square brackets between $D(2D-31)/7$ and $D(12D+31)/7$ and use $D\ge197$.

**Two integer approximations.** Set $g=\gcd(D,z-\sigma)$ and $d=D/g$, an odd integer. Write $Q=zH$. Since $\epsilon Q\equiv1\bmod g$, both signed factors below are $1\bmod g$,
$$
 \sigma z=1+gX,\qquad \epsilon\sigma H=1+gY.
$$
Allow negative $X,Y$. Interchange the two factors if necessary so that $1\le |X|\le |Y|$. Each factor in absolute value is at least 5. Thus
$$
 g^2|XY|\le(z+1)(H+1)<2Q<2D^3,\qquad |XY|\le2d^2 D. \tag{3}
$$
The central point is to use (2) **twice**. Put $h=d^2 U-XY$. Expanding the product gives
$$
 hD=d^2 W+d(X+Y),\qquad 2(XY+h)=d^2(\epsilon D-3+\epsilon W). \tag{4}
$$

If $A,B$ are integers with $B$ odd, then
$$
 D\le 2(|A|+|B|)|AD-BW|+3B^2. \tag{5}
$$
Indeed $2A^2-B^2$ is an odd integer. Multiply it by $D^2$ and write the result as $2(AD+BW)(AD-BW)+B^2(2W^2-D^2)$. Take absolute values, use (2) and divide by $D$.

First take $(A,B)=(h,d^2)$. The first equation of (4) and (3) give
$$
 |X|\,|hD-d^2W|\le4d^3D,\qquad |X|\,|h|\le |X|d^2+4d^3.
$$
If $|X|>24d^5$, the latter bound gives $2|h|\le3d^2$, while $|X|^2\le2d^2D$ gives $|X|\le D$. Multiply (5) by $|X|$ to obtain
$$
 |X|D\le20d^5D+3d^4|X|\le23d^5D,
$$
a contradiction. Hence $|X|\le24d^5$.

Next eliminate $Y$ from (4), obtaining $AD-BW=C$ for
$$
 A=2Xh-\epsilon d^3,\qquad B=d^2(\epsilon d+2X),\qquad
 C=d(2X^2-3d^2-2h).
$$
Again $B$ is odd. Since $|Xh|\le |X|d^2+4d^3$ and $|h|\le5d^3$, we have
$$
 |A|\le57d^7,\qquad |B|\le49d^7,\qquad |C|\le1165d^{11}.
$$
Now (5) gives
$$
 D\le2\cdot106\cdot1165\,d^{18}+3\cdot49^2 d^{14}
 \le254183\,d^{18}<2^{18}d^{18}.
$$
Substituting $d=D/g$ gives (1). $\square$

## From divisors to large prime powers

**Theorem 2.** Suppose $Q$ is composite. For every prime divisor $z$ of $Q$ and $\sigma_z=(2/z)$ we have unconditionally
$$
 \gcd(t_z,D)\le\gcd(z-\sigma_z,D)<2D^{17/18}.
$$
If (H) also holds, every prime power $v$ dividing the order of $w$ modulo $Q$, and therefore every prime power dividing $r_n$ or $s_n$, satisfies
$$
 \boxed{v<2D^{17/18}<4Q^{17/54}.} \tag{6}
$$
The proof of (6) works for any norm-one input satisfying (H).

**Proof.** The first assertion is immediate from (1) and the group order. For (6) write $j=k+\eta=2l$. Then
$$
 \frac{Q-\epsilon}{2}=
 \begin{cases}
 A_kP_j=a\cdot D\cdot(2P_l)\cdot A_l,&\epsilon=1,\\
 P_kA_j=b\cdot D\cdot(2P_l-1)\cdot(2P_l+1),&\epsilon=-1.
 \end{cases} \tag{7}
$$
The [addition identities](rank-obstruction.md#the-two-exponents) give the two products on the left of each line. For the lower line, $\epsilon=-1$ forces $j\equiv2\bmod4$, so $l$ is odd and $A_{2l}=4P_l^2-1$. This gives the extra split on the inert side.

The four factors in each line are pairwise coprime. For the main two factors use $P_j=A_k+\eta P_k$, $A_j=2P_k+\eta A_k$ and $A_k^2-2P_k^2=-1$. For the first two subfactors, $D=4a^2+3$ on the upper line and $D=8b^2-3$ on the lower. A common prime could only be 3. But $3\nmid a$ by the norm modulo 3, and $3\nmid b$ since the Pell rank of 3 is 4 and $u$ is odd. The last two subfactors are coprime by the norm at $l$ or because they are odd and differ by 2.

All factors other than $D$ are at most $2\alpha^l$ for $l=(3u+\eta)/2\ge u$. The bound follows from the two embeddings, in particular $2P_l+1\le2\alpha^l$ for $l\ge2$. As $\alpha^{2u}<4a^2+2\le D+1$,
$$
 2\alpha^l\le 2\sqrt\alpha\,(D+1)^{3/4}<4D^{3/4}<2D^{17/18}.
$$

Under (H) the order of $w$ divides $ne=(Q-\epsilon)/2$, coprime to $Q$. A prime power $v$ of that order must therefore occur in a single factor in (7). Only $D$ needs further work. The order is the lcm of the orders modulo the exact prime powers of $Q$. At $z^f$ reduction to $z$ has a $z$-group kernel, which cannot change the order here. Thus for at least one prime $z\mid Q$ we have $v\mid z-\sigma_z$. Since $Q$ is composite, (1) applies to that $z$. The inequality $D^3<8Q$ finishes (6). $\square$

**What follows in the opposite direction?** Under (H), any violation of (6) proves that $Q$ is prime. Hence it proves $r_n=s_n$. In particular a sufficiently large prime power at one neighbour leaves only the other neighbour available for a larger ratio. The bound does not force either side to contain such a prime power.

## Testing the ratio with a reduced exponent

Here is an exact consequence for the original question. Keep the hypothesis (H). Let $F$ be the largest divisor of $e$ whose prime-power divisors are all strictly below $2D^{17/18}$. The comparison can be made with integers by testing $v^{18}<2^{18}D^{17}$. The same conclusions hold with any $F'$ satisfying $F\mid F'\mid e$. Thus the test can use just the prime powers that have been identified.

Let $T$ be the unsigned order of $w^n$ modulo $Q$. Thus $T\mid e$ and $s_n\mid T\mid 2s_n$. Compute $y=w^F\bmod Q$.

* If $y^n\ne1$ then $T\nmid F$. By (6) this forces $Q$ prime, so the ratio is 1.
* If $y^n=1$ and $n\nmid F$, then $r_n=n s_n$ exactly when $y\notin\langle\delta\rangle$. Indeed $s_n\mid F$, so $r_n\mid F$ precisely at the smaller ratio. Since $y^n=1$, membership in $\langle\beta\rangle$ and in $\langle\delta\rangle$ coincide.
* If $y^n=1$ and $n\mid F$, divide $F$ by $n$ repeatedly as long as the result is integral and the new $n$th power is still 1. At the final exponent $f$ the same membership criterion applies to $w^f$. Indeed $T\mid f$ but $nT\nmid f$. If $n s_n\mid f$ then $nT\mid 2f$ and $T\mid f$, giving $nT\mid f$ as $n$ is odd.

In the usual case $n\nmid e$, the [norm-7 prediction](norm-seven.md#the-prediction) names the only possible common root. Put $d=e/F$ and let $j_n$ denote the predicted exponent of $\delta$ at $e$. We get
$$
 r_n=n s_n \quad\Longleftrightarrow\quad
 y^n=1\quad\text{and}\quad y\ne\delta^{j_n/d}\pmod Q ,
$$
where division in the exponent is modulo $n$. Indeed raising to $d$ is invertible on $n$th roots. The earlier [descent test](short-period.md#comparing-periods-without-a-size-cutoff) began at $e$. The new step is the permission to omit oversized prime powers even without knowing whether $Q$ is composite. It can leave $F=e$.

### Finite checks on the prime branch

There is a simple finite refinement for some smaller indices. Suppose $v$ is an odd prime dividing $e$ and $w^{ne/v}\ne1$ under (H). The order of $w$ then contains the full $v$-part of $ne$. Thus $nv$ divides the local group order at some prime $z\mid Q$. For $v\ne n$ this uses $n\mid z-\sigma_z$ independently, and for $v=n$ the nonreturn requires the full $n$-part of $ne$. With $L=2nv$ we have $L\mid z-\sigma_z$ since the group order is even.

If $Q$ were composite, write $\epsilon Q=(1+LX)(1+LY)$ as above. Both $X,Y$ are nonzero and $L^2 |XY|<2Q$. Thus
$$
 \operatorname{dist}\left(\frac{\epsilon Q-1}{L},L\mathbb Z\right)
 \le |X+Y|\le |XY|+1\le \lfloor 2Q/L^2\rfloor+1.
$$
In fact $(\epsilon Q-1)/L=X+Y+LXY$. The middle inequality follows from $(|X|-1)(|Y|-1)\ge0$. This is a direct signed-factor test and does not require the asymptotic size of the new bound.

| $n$ | $v$ | $L$ | Distance | Upper bound for composite $Q$ |
|---:|---:|---:|---:|---:|
| 29 | 269 | 15,602 | 909 | 367 |
| 41 | 4,663 | 382,366 | 45,820 | 23,897 |

In both rows direct powering verifies (H) and the indicated nonreturn. Equivalently, in these examples (H) on a composite would require $T\mid e/v$. The nonreturn proves primality and the smaller ratio. These are controls using [known Pell primes](https://mathworld.wolfram.com/PellPrime.html). The two indices belong to different pairs.

## Examples with every local period large

We tested a stronger condition than a long global period. For every prime $z\mid Q$ we require
$$
 w^{2na}\ne1\pmod z\quad(1\le a\le n). \tag{8}
$$
Consequently the local period modulo signs exceeds $n$, and $t_z>n$. In these examples the product of the prime powers with such long local periods is the entire modulus. The [previous check](short-period.md#checking-the-range-without-factors) ruled out returns modulo $Q$ as a whole.

**How to check all factors together.** Let $c_a$ be the scalar coefficient of $w^{2na}\bmod Q$. At a prime $z\mid Q$, $c_a=1\bmod z$ is equivalent to $w^{2na}=1\bmod z$. Indeed $1-2y^2=1$ implies $y=0$ in the field of odd characteristic, even when the quadratic algebra splits. We compute
$$
 \gcd\left(Q,\prod_{n/2<a\le n}(c_a-1)\right).
$$
It is 1 exactly when (8) holds. Each smaller positive return time has a multiple in this interval by repeated doubling. The [GMP checker](check_large_local.c) uses $c_{a+1}=2c_1c_a-c_{a-1}$ and reduces the product modulo $Q$ after every step. For (H) the same scalar criterion at exponent $ne$ tests whether any prime divisor passes.

**A full ratio proof at $k=75$.** The indices are 149 and 151. At both, the scalar differences in (8) are units for every time tested. At $n=151$, $105097$ and $948281$ divide $Q$ and
$$
 w^{109272}=(\beta^2)^{45}\pmod{105097},\qquad
 w^{109272}=(\beta^2)^{54}\pmod{948281}.
$$
Both copies of $\beta^2$ have order 151. Hence $w^a=\beta^j\bmod Q$ gives $45a\equiv54636j\equiv54a\bmod151$, forcing $151\mid a$ and $151\mid j$. Since $\beta^{151}=-1$, the return times are exactly 151 times the signed return times. This proves $r_{151}=151s_{151}$. Both half powers fail. The two divisors were already [recorded](gap-pairs.txt). The all-divisor statement and the full Lean proof are the additional checks here.

At $k=95{,}835$ we likewise verified (8) on both sides. The [earlier witness](long-factors.txt) at $n=191{,}671$ proves the larger ratio there. This pair is already in the earlier count.

**Four new exclusions.** The previously open list began with the following four $k$. For all four, (8) holds on both sides. At the lower index, if $x$ is the scalar coefficient of $w^{ne}\bmod Q$, the exact computation gives $\gcd(Q,x-1)=1$. Thus **every prime divisor fails the half power** there.

| $k$ | $2k-1$ | $2k+1$ | Bit length of lower $Q$ |
|---:|---:|---:|---:|
| 72,801 | 145,601 | 145,603 | 185,138 |
| 74,709 | 149,417 | 149,419 | 189,991 |
| 75,525 | 151,049 | 151,051 | 192,066 |
| 76,221 | 152,441 | 152,443 | 193,836 |

These failures exclude the premise and simultaneous Pell primality. We infer no ratio from them. With the [earlier 6,177 exclusions](long-orders.md#further-checks-and-coverage) this covers **6,181 of 7,369** genuine pairs through $k=10^6$, including all 862 through $77{,}294$. The [remaining 1,188 pairs](long-remaining.txt#L5) are exactly the suffix starting at line 5, with 593 in class 3 and 595 in class 9 modulo 12. The first remaining indices $k$ in those classes are 77,295 and 77,925. The consecutive Lean bound stays at $k=11{,}480$.

## Verification and replay

[LargeLocal.lean](LargeLocal.lean) proves the parameter identities from the norm equations, the quadratic estimate, the two approximation steps, the bound on $g$ from the signed factorization and size hypotheses, and the final divisibility logic for the reduced test. The Pell parametrization, the passage from prime powers in a group order to (6), and the finite prime certificates are written arguments. [ConcreteReturns.lean](ConcreteReturns.lean) in namespace `ShortPeriod.AllLong75` checks the genuine pair, all the scalar coprimality tests on both sides, both full half-power failures and the exact return-time statement at 151.

The [Python replay](check_large_local.py) checks the identities and the four pairwise coprime factors at all 412 indices through $k=12{,}000$, both signs at 202 proper divisors, and the examples. It checks [ten local-period diagnostics](large-local.txt) and [four half-power diagnostics](large-half.txt). The local-period rows give $n$, the bit length of $Q$, $c_n$ and the interval product after reduction modulo $Q$, and the result. The half-power rows give $n$, the bit length, both coefficients of the full power, and the result. The printed residues are reduced further modulo $10^9+7$ for comparison. The gcds and decisions use the complete residues.

From the repository root with GMP available, the following commands check the Lean files and compare the C program against direct two-coordinate multiplication at 14 indices. The direct version checks every time from 1 to $n$. These commands read the larger diagnostics from disk.

~~~sh
./lab lean problems/oeis-a267297/LargeLocal.lean
./lab lean problems/oeis-a267297/ConcreteReturns.lean
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/check_large_local.c $(pkg-config --cflags --libs gmp) -o .local/check-large-local
python3 -B problems/oeis-a267297/check_large_local.py --controls .local/check-large-local
~~~

To regenerate and compare all 14 large computations as well, run

~~~sh
python3 -B problems/oeis-a267297/check_large_local.py --recompute .local/check-large-local
~~~

**Unresolved case.** The bound limits individual prime powers. A large order can still combine many smaller powers of distinct primes. We have no proof that the reduced-power comparison must fail at one neighbour when both half powers pass. Two prime Pell numbers would automatically pass with both ratios small.
