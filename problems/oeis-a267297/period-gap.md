# When is the period ratio $n$?

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous short-period note, #2881514](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2879515)

**The question remains open.** For odd $k\ge7$ suppose $p=2k-1$ and $q=2k+1$ are prime. If both half powers pass, must $r_n=n s_n$ for $n=p$ or $q$?

We give an exact test using two prime divisors, valid even without the half powers. Whenever the ratio is $n$, two divisors suffice to prove it. The arithmetic of norm 7 can force a further, unseen divisor to disagree with the prediction. At 2,421 indices in our sample, it forces a **third distinct prime** to disagree. We also count how many alternatives to the given input remain if we retain its $n$th power and character sum.

## Setup

Let $\theta^2=2$, $(1+\theta)^n=A_n+P_n\theta$, $Q=P_n$, $\epsilon=(2/n)$ and $e=(Q-\epsilon)/(2n)$. We work with either $n=p$ or $n=q$. Put
$$
 \gamma=3+\theta,\qquad w=\gamma/\bar\gamma=(11+6\theta)/7,
 \qquad \delta=-3-2\theta .
$$
Congruences modulo $Q$ are coefficientwise with one **global** sign. The [periods](short-period.md) and the half power are
$$
 r_n=\min\{a>0:w^a=\pm\delta^b\text{ for some }b\},\qquad
 s_n=\min\{a>0:w^{na}=\pm1\},\qquad
 w^{ne}=1.\tag{H}
$$
The label (H) refers only to the last equality. We have $r_n/s_n\in\{1,n\}$. Also $\delta^n=1$ since $A_n^2-2Q^2=-1$, and $\delta$ has order $n$ at every prime dividing $Q$, by its second coefficient. These primes differ from $2,7,n$ since $Q$ is odd, $Q\equiv1\bmod7$ and $Q\equiv\epsilon\bmod n$.

If $Q$ is prime, its norm-one group is cyclic and $w^{ne}=(7/Q)=1$ by the [local norm formula](norm-seven.md#why-the-sign-is-positive) and $Q\equiv1\bmod28$. In a cyclic group the ratio here is 1. Consequently a proof of the proposed implication would settle R1.H2.

## Two prime divisors suffice

Write $Q=\prod_i z_i^{f_i}$ with distinct primes $z_i$. Put
$$
 \sigma_i=(2/z_i),\qquad S_i=z_i-\sigma_i=n^{d_i}u_i,\qquad n\nmid u_i .
$$
The local norm-one group has order $S_i$ and is cyclic. In the split case it is isomorphic to $\mathbb F_{z_i}^\times$, and in the inert case it is the norm kernel in $\mathbb F_{z_i^2}^\times$. In particular $d_i\ge1$.

Compute $h_i$ as the least $h\ge0$ such that $w^{u_i n^h}=1\bmod z_i$. Thus $n^{h_i}$ is the $n$-part of the order of $w$ at $z_i$. If $h_i>0$, define the **normalized root**
$$
 X_i=\left(w^{u_i n^{h_i-1}}\right)^{u_i^{-1}\bmod n}=\delta^{a_i}\pmod{z_i},
 \qquad a_i\in\mathbb F_n^\times .
$$
For $h_i=0$ use $X_i=1$ and $a_i=0$. The normalization removes the dependence on the prime-to-$n$ multiplier $u_i$.

**Theorem 1.** No half-power hypothesis or reciprocity law is needed.
$$
 \boxed{\quad r_n=n s_n
 \quad\Longleftrightarrow\quad
 (h_i,a_i)\ne(h_j,a_j)\text{ for some }i,j.\quad} \tag{1}
$$
Equal exponents mean agreement on the **same power of $\delta$** in two different rings. Direct comparison of the integer coordinate pairs would be meaningless.

**Proof.** In the norm-one group modulo $Q$, quotient by the two global signs and write $x,d$ for the images of $w,\delta$. Let $t$ be the order of $x$. Then
$$
 s_n=t/\gcd(t,n),\qquad
 r_n=t/|\langle x\rangle\cap\langle d\rangle|.
$$
If $n\nmid t$ the ratio is 1. Otherwise it is 1 precisely when the unique subgroup of order $n$ in $\langle x\rangle$ equals $\langle d\rangle$. Equivalently the ratio is $n$ precisely when $\langle x,d\rangle$ is noncyclic.

Reduction at all $z_i$ determines the $n$-primary part faithfully. Indeed the kernel at $z_i^{f_i}\to z_i$ has order a power of $z_i$ by the successive congruence filtration, and removing signs changes orders only at 2. This also justifies computing with unsigned local roots. An element of odd order has a unique odd-order lift across the sign quotient in this abelian group.

Write $H_*=\max h_i=v_n(t)$. When $H_*>0$, project $w$ to its $n$-primary part and raise to $n^{H_*-1}$. This gives a generator of the order-$n$ subgroup above. Its reductions are 1 where $h_i<H_*$ and $X_i$ elsewhere. A nonidentity power of $\delta$ of order $n$ is nontrivial at **every** factor. Hence all the $h_i$ must agree, and then all the $a_i$ must agree. The converse follows from faithful reduction. The same proof applied to just two factors shows why a disagreement at any pair suffices even if another factor has greater height. $\square$

The local roots can also be compared after mapping $w^{s_n}$ to each factor modulo signs. In each local group this is a power of $\delta$. If every pair admits a common exponent, fixing one reference factor makes that exponent unique modulo $n$, hence common to all. This version is formalized below. Formula (1) avoids finding $s_n$.

**Example.** At $k=23{,}529$ and $n=47{,}057$, two factors give

| $z_i$ | $u_i$ | $h_i$ | $X_i$ | (H) modulo $z_i$ |
|---:|---:|---:|:---|:---|
| 2,164,621 | 46 | 1 | $(1855391,618464)$ | passes |
| 4,423,357 | 94 | 1 | $(2591334,1802958)$ | passes |

No exponent from 0 through 47,056 gives both roots. There is a shorter certificate for this example. Put $\beta=-\delta$ and $L=2162=\operatorname{lcm}(46,94)$. Direct powering gives
$$
 w^L=(\beta^2)^{20764}\pmod{2164621},\qquad
 w^L=(\beta^2)^{26373}\pmod{4423357}.
$$
In both rings $\beta^2$ has order 47,057. If $w^a=\beta^b\bmod Q$, raising to $L$ gives
$$
 20764a\equiv1081b\equiv26373a\pmod{47057}.
$$
Thus $47057$ divides **both** $a$ and $b$. Since $\beta^n=-1\bmod Q$, the full set of returns is exactly
$$
 \{a\ge0:w^a\in\langle\beta\rangle\}
 = \{47057c:c\ge0,\ w^{47057c}=\pm1\bmod Q\}.
$$
This proves $r_n=47057s_n$ for the full Pell number. Also $2162\mid e$, explaining the two passing local half powers. Lean checks these claims. The other index 47,059 also passes (H) at 94,117. The [full half powers](order-seven.md#a-case-where-the-sampled-half-powers-all-pass) fail on both sides, so this example establishes no simultaneous full pass.

## What norm 7 adds

Recall the [signed character identity](norm-seven.md#proof-of-the-return-statements) for this fixed input. With $t_0^2=-3$ and brackets denoting coefficient extraction, let
$$
 C=\frac{[\theta]\,(3+\theta)^{n^2-1}-3[t_0]\,(2+t_0)^{n^2-1}}{n}\bmod n,\qquad
 j=\epsilon C/2\bmod n,\qquad E=v_n(e).
$$
For $w^{S_i/n}=\delta^{c_i}\bmod z_i$ the identity is
$$
 \sum_i f_i\sigma_i c_i=C,\qquad
 c_i=\begin{cases}u_i a_i&h_i=d_i,\\0&h_i<d_i.\end{cases} \tag{2}
$$
The second equality follows by powering. The first is the higher reciprocity input. All sums of exponents are in $\mathbb F_n$.

**Theorem 2.** When $C\ne0$, even without (H),
$$
 \boxed{\quad r_n=s_n\quad\Longleftrightarrow\quad
 (h_i,a_i)=\left(E+1,\frac{j}{e/n^E}\right)
 \text{ at every }z_i.\quad} \tag{3}
$$
In particular, a single factor with $d_i\le E$ proves the larger ratio without computing $w$ at that factor. At $n=31$, $C=22$ and $e\equiv31\bmod31^2$. The factor 61 has $d_i=1$, so the ratio is 31 despite a passing half power at 61.

For $C=0$, the ratio is 1 exactly when all heights are zero or there is a common positive height $h\le E$ and a common $a_i$. In particular $C=E=0$ leaves only the all-zero case for ratio 1.

**Proof.** Since $\prod_i\sigma_i^{f_i}=(2/Q)=\epsilon$ by the odd Pell residues modulo 8,
$$
 1+2\epsilon n e=\epsilon Q=\prod_i(1+\sigma_i n^{d_i}u_i)^{f_i}. \tag{4}
$$
If the common height is $h>0$, all $d_i\ge h$, hence $h\le E+1$. Reducing (4) modulo $n^{h+1}$ gives
$$
 \sum_{d_i=h} f_i\sigma_i u_i=2\epsilon e/n^{h-1}\pmod n .
$$
For common exponent $a\ne0$, (2) makes $C$ equal to $a$ times this sum. It vanishes precisely when $h\le E$. All heights zero also gives $C=0$. Apply (1) in the other direction. $\square$

Under (H), for $C\ne0$ we therefore have
$$
 r_n=s_n\quad\Longleftrightarrow\quad w^e=\delta^j\bmod Q. \tag{5}
$$
Indeed (H) kills the prime-to-$n$ part of $w$ on raising to $e$ and bounds every $h_i$ by $E+1$. At that height $w^e$ reduces to $X_i^{e/n^E}$, and at smaller heights to 1. Both sides of the equality in (5) are $n$th roots, so reduction to the primes suffices. For $C=0$ and $E>0$, the test (1) still requires checking agreement at smaller heights when $w^e=1$.

### How much of the modulus must disagree?

Call a prime bad if it violates the right side of (3), assuming $C\ne0$. Under (H) these are exactly the primes where $w^e\ne\delta^j$. Write $D$ for their product **without multiplicities**. We obtain a quantitative alternative without assuming (H),
$$
 r_n=n s_n\quad\Longrightarrow\quad D\ge6n^2-1. \tag{6}
$$
More precisely, a lone bad prime must satisfy $d_i\ge E+2$.

To see this, first note $f_i<n$ since $z_i\ge2n-1$ and $Q<(1+\sqrt2)^n$. Suppose all but one prime agree, so the others have $d_i\ge E+1$. If the exceptional $d_i<E+1$, its first nonzero term in (4) cannot cancel modulo $n^{d_i+1}$. Thus every $d_i\ge E+1$. If the exceptional $d_i=E+1$, subtract the predicted exponent $a_*=j/(e/n^E)$ times the expansion of (4) at height $E+1$ from (2). All good terms cancel, leaving
$$
 f_i\sigma_i(c_i-u_i a_*)=0 .
$$
This forces $c_i=u_i a_*\ne0$ and then $(h_i,a_i)=(E+1,a_*)$, a contradiction.

Every $z_i$ is $1\bmod4$ since $A_n^2\equiv-1\bmod z_i$. Thus a lone bad prime has the form $2bn^2+\sigma_i$, where $b\equiv0\bmod4$ for $\sigma_i=1$ and $b\equiv3\bmod4$ for $\sigma_i=-1$, using $n^2\equiv1\bmod8$. It is at least $6n^2-1$. With two distinct bad primes the smaller is at least $2n-1$ and the larger at least $6n-1$. Indeed in $2bn+\sigma_i$ only $b=1,\sigma_i=-1$ can give a smaller value, by the same residues modulo 8. Their product exceeds the bound in (6).

### When two known primes force a third

There is a useful way to certify a further disagreement without locating the next divisor. Define
$$
 \Delta_i=e c_i-j S_i/n,\qquad
 T_i=w^{e S_i/n}\delta^{-jS_i/n}=\delta^{\Delta_i}\pmod{z_i}.
$$
Reducing (4) at height 1 and using (2) yields the exact cancellation
$$
 \boxed{\ \sum_i f_i\sigma_i\Delta_i=0\pmod n.\ } \tag{7}
$$
A nonzero term precludes the smaller ratio by (3) and its zero-character case. Indeed if $E=0$ the predicted $c_i$ is $j(S_i/n)/e$, while for $E>0$ either $j=0$ or every $d_i\ge2$ at ratio 1. A nonzero **partial sum** forces some other distinct prime with $\Delta_i\ne0$. Under (H) each such prime has $d_i=1$, since $w^{ne}=1$ kills $w^{e S_i/n}$ when $n^2\mid S_i$.

For two known factors appearing once, the sum vanishes precisely when $T_1^{\sigma_1}$ and $T_2^{-\sigma_2}$ are the same power of $\delta$. This is a second application of the comparison in (1).

At $k=4{,}815$, $n=9{,}629$, the primes 57,773 and 239,492,489 both give $h_i=1$ and $X_i=\delta^{5745}$. They agree with **each other**. But $C=6149$, $j=1740$ and $e\equiv8596\bmod n$, so (3) requires $a_*=8052$. Both primes occur once. Their signed weights $\sigma_i S_i/n$ are $-6,5614$ modulo $n$. The partial sum is $(5745-8052)e(-6+5614)\ne0$. Thus some third prime must disagree as well. On the other side, $n=9{,}631$, the primes 132,922,593,217 and 11,611,544,978,533 already disagree by (1).

## Which information could force the larger ratio?

Here is a limitation on arguments that use (H), the full value of $w^n$ and the character sum. It also isolates a role for integrality.

**Theorem 3.** Suppose (H) holds at $n$, $n\nmid e$ and $Q$ has $t$ distinct prime factors. Among norm-one residues $x$ modulo $Q$ impose
$$
 x^n=w^n,\qquad \sum_i f_i\sigma_i c_i(x)=C,
 \qquad x^{S_i/n}=\delta^{c_i(x)}\pmod {z_i}.
$$
There are exactly $n^{t-1}$ such residues. All have the same signed period $s_n$ and pass (H). **Exactly one has ratio 1.** Every other one has ratio $n$. This includes $C=0$.

**Proof.** At $z_i^{f_i}$ we can write $x=w\delta^{b_i}$ uniquely with $b_i\bmod n$. Indeed $x/w$ is an $n$th root, and the reduction kernel has order prime to $n$. The sum condition becomes
$$
 \sum_i f_i\sigma_i(S_i/n)b_i=0.
$$
The coefficients sum to $2\epsilon e\ne0$ by (4), so the equation has rank one. Now $w^e=\delta^{g_i}$ locally for some $g_i$ by (H). As $b_i$ varies, $x^e=\delta^{g_i+e b_i}$ ranges bijectively over the $n$ roots, independently at each prime power. A common exponent is equivalent to ratio 1. In fact $s_n\mid e$ and $n\nmid e$, hence $r_n\mid e$ exactly when $r_n=s_n$, and the odd order of $x^e$ excludes a negative sign. The same calculation as (3) forces the common exponent to be $j$, including when it is zero. This choice is attained, since $\sum f_i\sigma_i(S_i/n)g_i=eC$ by raising $w^e$ to $S_i/n$. $\square$

For a pair satisfying the hypotheses at both indices, the two lists combine independently by CRT. The following construction shows that even **one common rational input of exact norm 7** can realize any such joint choice.

Choose $v\in\mathbb Z[\theta]$ with
$$
 v\equiv\delta^{b_i/4}\pmod {z_i^{f_i}}\quad\text{on each side},\qquad
 v\equiv1\pmod {7p^2q^2}.
$$
The exponents use the inverse of 4 modulo the respective index. The Pell moduli are coprime since $\delta$ has different orders there, and all their prime factors exceed $q$ by $z_i\ge 2n-1$. The coefficientwise Chinese remainder theorem applies. Then
$$
 \xi=\gamma v/\bar v,\qquad N(\xi)=7,\qquad \xi/\bar\xi=w(v/\bar v)^2 .
$$
The last expression realizes $w\delta^{b_i}$ because $v$ has local norm 1. The denominators are units at the indicated primes, and $\xi\equiv\gamma\bmod 7p^2q^2$. The character sum was imposed explicitly. We do not assume the reciprocity formula for arbitrary rational inputs.

**What changes for integral inputs?** If $\xi$ were integral and $\xi\equiv\gamma\bmod7$, then $\xi/\gamma=1+(\xi-\gamma)\bar\gamma/7$ would be an integral unit of norm 1. Such units are $\pm(3+2\theta)^l$. Indeed after a sign and a power of $3+2\theta$ the positive real value can be put in $[1,3+2\theta)$. Its $\theta$ coefficient is then in $[0,2)$, and coefficient 1 would require an integer square equal to 3. Thus $\xi/\bar\xi=w\delta^{2l}$ is a common rotation at all factors. The sum condition forces $2l=0\bmod n$ when $n\nmid e$. The only surviving integral residue is the original $w$. The count by itself gives no way to decide whether this particular residue is the unique ratio-1 choice.

### An unconditional check of the rational relaxation

At $k=9$ take $v=A+B\theta$ and $\xi=\gamma v/\bar v$ as above. Here we prescribe $(\xi/\bar\xi)^n=1$ at both indices. This replaces the actual $w^n$, which fails (H) there. The columns of exponents refer respectively to $137,8297\mid P_{17}$ and $37,179057\mid P_{19}$.

| $A$ | $B$ | Exponents of $\delta$ at 17 | At 19 | Ratios |
|---:|---:|:---:|:---:|:---:|
| 1222520132475542657 | 4244089343637403456 | 15, 15 | 3, 3 | 1, 1 |
| 2592046681947491308 | 4043039716259921083 | 1, 13 | 3, 4 | 17, 19 |

Both rational inputs have norm 7, agree with $\gamma$ modulo $7(17\cdot19)^2$, have the same local orders, have character sums $11,13$, and pass both full half powers. Both signed periods are 1. These examples show why the rational extension fails. They say nothing against the proposed implication for $\gamma$. In particular the first example violates the [return bound for that fixed input](order-seven.md#a-uniform-lower-bound-for-returns).

## Checks and scope

We used all 7,369 genuine pairs with $k\le10^6$. Every $C$ is nonzero in this range, and 31 is the only index with $n\mid e$.

| Evidence | Indices | Distinct $k$ |
|:---|---:|---:|
| Two explicit primes disagree by (1), independent of higher reciprocity | 2,422 | 2,219 |
| Two explicit nonzero terms force a third by (7) | 2,421 | 2,218 |
| Ratio $n$ follows at one or both indices using (3) | 8,090 | 6,031 |
| Ratio $n$ at both indices using (3) | 4,118 | 2,059 |

These rows overlap. The [two-prime data](gap-pairs.txt) give one comparison at each of 2,423 indices. At 19 the heights are 1 and 2. The other 2,422 comparisons have both heights 1. Only 9,629 gives a common normalized root. At 74 indices **both selected primes** pass the local half power and still give a disagreement. The signed partial sums vanish only at 17 and 19, where the two primes already account for the entire modulus.

The one-prime count adds [44 new pairs](gap-factors.txt) to the previous 5,987 and a second side at $k=4{,}815$. Each new factor at the 44 pairs also fails the local half power. At [eight more pairs](gap-half.txt) direct full-modulus computation shows that (H) fails at the lower index. This last calculation makes no claim about the ratio.

In total $6{,}075+44+8=6{,}127$ pairs are excluded from being counterexamples to the proposed implication, including all 749 through $k=65{,}420$. The [1,242 remaining pairs](gap-remaining.txt) begin at 65,421. Failure of a previous short lift suffices for this count, since (H) with ratio 1 implies $r_n=s_n\mid e$. No genuine pair passing both full half powers was established. The remaining list refers to these combined tests. The [earlier consecutive Lean bound](README.md) remains $k=11{,}480$.

### Reproduction

* [OrderSeven.lean](OrderSeven.lean) proves the projection implication, the two-projection equivalence under local cyclicity and separation hypotheses, and the finite-sum implication from noncancellation to a further nonzero term. The arithmetic of reduction, higher reciprocity, and the rational construction are written arguments.
* [ConcreteReturns.lean](ConcreteReturns.lean), namespace `ShortPeriod.Gap47057`, checks the explicit full-modulus result and the two passing local powers at $k=23{,}529$. It uses kernel reduction. The range counts are computational.
* [Python](check_period_gap.py) verifies the prime divisors, multiplicities for the two-prime comparisons, powers, rational examples and coverage accounting. For the 44 new records we searched the multiplier range $2^{27}$ to $2^{28}$ using [the existing scanner](scan_factors.c). Only the positive witnesses are needed. The checker takes the older full-power records from the [previous stages](short-period.md#checking-the-range-without-factors).
* [The C comparison](check_gap_pair.c) uses $\delta^i=U_i+V_i\theta$. It checks the same exponent at two primes by iterating $U_0=1$, $U_1=-3$, $U_{i+2}=-6U_{i+1}-U_i$ and $U_{i+1}=-3U_i-4V_i$ for $0\le i<n$. Every modulus is odd and below $2^{60}$, so two successive scalar coordinates determine the root and the expressions with $7z_i$ fit in 64 bits.
* The first Python run reads eight saved half-power diagnostics. The last two commands recompute those powers with GMP. Each record stores the index, the bit length of $Q$, the two reduced coefficients modulo $10^9+7$ and the verdict. The test itself works modulo all of $Q$. A separate direct squaring at 120,689 reproduced both recorded coefficients.

~~~sh
./lab lean problems/oeis-a267297/OrderSeven.lean
./lab lean problems/oeis-a267297/ConcreteReturns.lean
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/check_gap_pair.c -o .local/gap-pair
python3 -B problems/oeis-a267297/check_period_gap.py --pairs .local/gap-pair
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/pell_lift.c $(pkg-config --cflags --libs gmp) -o .local/gap-half
python3 -B problems/oeis-a267297/check_period_gap.py --pairs .local/gap-pair --half .local/gap-half
~~~
