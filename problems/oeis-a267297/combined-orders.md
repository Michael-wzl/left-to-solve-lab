# How much of a Pell period can small prime powers supply?

December 29, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous prime-power bound on the board, #3335894](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3334292)

**The universal implication remains open.** We can bound the product of all the small prime powers at once. We also obtain a restriction on the entire period, independent of the sizes of its prime factors.

* For any fixed $0<\eta<2$, prime powers up to $n^{2-\eta}$ together supply at most $\exp(n^{1-\eta/2+o(1)})$ of a passing period. This holds at every index. For almost all indices there is a [stronger restriction at a smaller cutoff](#what-a-counterexample-would-require).
* Write $T$ for the full order of $w^n$. On a composite side passing the half power with the smaller ratio, $e/T$ must grow faster than every fixed power of $n$, with [one explicit exceptional case](#when-can-the-products-be-equal). The argument covers **all** local orders even if each exceeds $n$.
* A [comparison on a divisor of the modulus](#testing-all-small-primes-at-once) can prove the larger ratio. In a sweep of 170 previously unresolved pairs, a pass would require **every** local order on that side to contain a prime over two million. Four separate computations disprove the half power at the first four pairs.

## Notation

Take odd $k\ge7$ with both $p=2k-1$ and $q=2k+1$ prime. At either $n=p,q$ put
$$
 \alpha=1+\sqrt2,\quad \alpha^j=A_j+P_j\sqrt2,\quad
 Q=P_n,\quad \epsilon=(2/n),\quad e=(Q-\epsilon)/(2n),\quad
 w=(11+6\sqrt2)/7,\quad \delta=-\beta=-\alpha^2.
$$
In the quadratic coefficient ring modulo $Q$ set
$$
 r=\min\{a>0:w^a\in\langle\beta\rangle\},\quad
 s=\min\{a>0:w^{na}=\pm1\},\quad T=\operatorname{ord}_Q(w^n).
$$
The sign is global. We have $T\in\{s,2s\}$ and $r/s\in\{1,n\}$. The question asks whether $r=ns$ must occur on at least one side when both sides satisfy
$$
 \mathrm{(H)}\qquad w^{ne}=1,\quad\text{equivalently } T\mid e .
$$
In particular, two prime Pell numbers would both pass with $r=s$ by the [cyclic group and norm calculation](period-gap.md#setup). Any proof would have to exclude this possibility.

For $z^f\parallel Q$ write $\sigma_z=(2/z)$, $S_z=z-\sigma_z$ and $t_z=\operatorname{ord}_{z^f}(w^n)$. The norm-one group at $z$ has order $S_z$ divisible by $2n$, as $\beta$ retains order $2n$ there. Under (H) reduction to $z$ preserves $t_z$ because its kernel is a $z$-group and $z\nmid e$. In particular
$$
 T=\operatorname{lcm}_{z\mid Q}t_z,\qquad t_z\mid S_z/n\quad\text{under (H)}.
$$

## Multiplying the small prime powers

Let $Y\ge2$. Define
$$
 A(Y)=\gcd(e,\operatorname{lcm}(1,2,\ldots,\lfloor Y\rfloor)),\qquad
 F_\sigma(v)=\sum_{d\mid v} d^{1-2\sigma}\quad(1/2\le\sigma<1).
$$
The cap applies to prime powers. If $2^{10}\mid e$ and $Y=100$, the contribution at 2 is $2^6$. Under (H) this one $A(Y)$ is a multiple of every divisor of every local order whose prime powers are at most $Y$.

**Theorem 1.** Uniformly in $n,Y$, for fixed $1/2\le\sigma<1$,
$$
 \boxed{\log A(Y)\ll_\sigma Y^\sigma\log Y\,
          \big(F_\sigma(n-1)+F_\sigma(n+1)\big).} \tag{1}
$$
This requires no half power. For $Y=n^{2-\eta}$, take $\sigma=1/2$ and use the elementary divisor bound $\tau(v)=v^{o(1)}$. Thus $\log A(Y)\le n^{1-\eta/2+o(1)}$. The divisor bound follows, for any $a>0$, from $b+1\le 2^b\le \ell^{ab}$ at primes $\ell\ge 2^{1/a}$ and a constant times $\ell^{ab}$ at each of the finitely many smaller primes.

In particular, if (H) holds and $T\ge Q^\theta$ for fixed $\theta>0$, removing all the powers in $A(n^{2-\eta})$ still leaves
$$
 \frac{T}{\gcd(T,A(n^{2-\eta}))}\ \ge\ Q^{\theta-o(1)} .
$$
The same conclusion holds for any individual $t_z\ge Q^\theta$. The [previous bound](large-local.md#from-divisors-to-large-prime-powers) applied separately to each prime power and needed compositeness to improve the exponent.

**Proof.** Every odd prime $\ell\mid e$ divides $P_{n-1}P_{n+1}=P_n^2-1$ by Cassini's identity at odd $n$. Its [Pell rank](rank-obstruction.md#the-rank-obstruction) $d$ divides $n-1$ or $n+1$, and $d\mid\ell-(2/\ell)$. Group the primes by $d$. Since they divide $P_d<\alpha^d$, each group contains $O(d)$ primes. The $j$th smallest is $\gg jd$ because all lie in the two classes $\pm1\bmod d$ and $d\ge3$. Hence
$$
 \sum_{\ell:\,\operatorname{rank}(\ell)=d}\ell^{-\sigma}
 \ll_\sigma d^{-\sigma}\sum_{j\ll d} j^{-\sigma}
 \ll_\sigma d^{1-2\sigma}.
$$
Each prime $\ell\le Y$ contributes at most $\log Y$ to $\log A(Y)$ and $1\le(Y/\ell)^\sigma$. Sum the estimate over the two divisor lists, absorbing 2 in the constant. $\square$

### What a counterexample would require

Fix $0<\eta<1/2$, $0<\delta_0<2$ and $B>0$. In $X/2<k\le X$, outside $O_{\eta,\delta_0,B}(X/(\log X)^B)$ indices, the following holds at **both** neighbours. Put
$$
 Y=(\log n)^{2-\delta_0},\quad A=A(Y),\quad u_z=t_z/\gcd(t_z,A).
$$
If (H) holds and $r=s$, then for all sufficiently large $X$,
$$
 \boxed{\log\prod_{\substack{z^f\parallel Q\\u_z\le n^{1/2-\eta}}} z^f
        \ \le\ n^{1-\eta/2}.} \tag{2}
$$
Thus, apart from $Q^{o(1)}$ of the modulus, the part left in each local order after removing the capped powers must still exceed $n^{1/2-\eta}$. The exceptional count is absolute. It uses no conjecture on the number of twin primes and gives no claim for a particular exceptional pair.

**Proof.** For each fixed $\sigma>1/2$, every fixed positive moment of $F_\sigma(v)$ is bounded on average over all integers $v\le 3X$. Indeed set $\lambda=2\sigma-1$. For fixed $b>0$ the geometric series at each prime gives
$$
 F_\sigma(v)^b\le\prod_{\ell\mid v}(1+C_{b,\sigma}\ell^{-\lambda}).
$$
Expand the product over squarefree divisors and bound their frequencies by $1/d$. The resulting Euler product converges since $1+\lambda>1$.

Choose $\sigma>1/2$ close enough that $(2-\delta_0)\sigma<1$ and $\sigma<1/2+\eta/2$. Choose $c>0$ with $(2-\delta_0)\sigma+c<1$. Taking $b>B/c$, the moment bound gives $F_\sigma(n\pm1)\le(\log X)^c$ outside the stated set, simultaneously for both neighbours. Equation (1) yields $A=n^{o(1)}$. The same rank sum also gives
$$
 \#\{u\mid e:u\le Z\}
 \le Z^\sigma\prod_{\ell\mid e}(1-\ell^{-\sigma})^{-1}
 \le Z^\sigma\exp\!\big(O_\sigma((\log X)^c)\big)
 = Z^\sigma n^{o(1)} .
$$

For each $u_z\le Z=n^{1/2-\eta}$ we have $u_z\mid e$ and $t_z\mid A u_z$. Apply the [product bound for the smaller ratio](long-orders.md#the-product-bound) to all $A u$ for $u\mid e$, $u\le Z$. Its right hand side is at most
$$
 \sqrt{n A Z\log\alpha\log7}\ Z^\sigma n^{o(1)}
 \le n^{1-3\eta/4+o(1)}.
$$
This proves (2). The earlier area bound works here because $r=s$ supplies a *common* Pell power over the factors covered by each exponent. $\square$

## An upper bound for the entire period

Here the number of small powers and the size of their product are unrestricted. We compare $\prod_i(z_i-\sigma_{z_i})$ with $(\prod_i z_i)-\epsilon$.

Write $Q=z_1\cdots z_m$ in increasing order, repeating primes according to multiplicity. Set $S_i=z_i-\sigma_{z_i}$ and $R=Q-\epsilon$. Suppose $Q$ is composite, so $m\ge2$. We have $z_i\ge 2n-1$ and $m<n$ since $Q<\alpha^n$ and $z_i>\alpha$.

**Theorem 2.** Take any $T\mid e$ with $nT\mid\operatorname{lcm}_i S_i$. Put $M=e/T$ and $K=24mM$. Then
$$
 \boxed{(2n)^{m-1}\le8M,\qquad
  \prod_i S_i\ne R\ \Longrightarrow\ K Q\le K^{2^m}.} \tag{3}
$$
Under (H) we can use the actual $T$ throughout. Even without (H) we may use $\gcd(e,\operatorname{lcm}_i(S_i/n))$.

Combining the two bounds, on composite indices with $\prod_i S_i\ne R$,
$$
 \boxed{\log M\ \ge\
 \frac{(\log n)^2-2\log n\log\log n}{\log 2}-O(\log n).} \tag{4}
$$
In particular for a fixed $m$ we already have $M\ge Q^{1/(2^m-1)}/(24m)$ from (3). If $m$ varies, we can assume $\log M\le 2(\log n)^2$, since otherwise (4) holds. Then $\log K=O((\log n)^2)$. Since $\log Q$ is of order $n$, the second inequality in (3) gives $2^m\gg n/(\log n)^2$. Insert this lower bound on $m$ into the first inequality.

**Proof of (3).** Put $N=nT$, so $R=2MN$ and $Q\le4MN$. Every $S_i$ is a multiple of $2n$. Therefore
$$
 (2n)^{m-1}N\mid \prod_i S_i,
$$
by factoring $2n$ out of the lcm and using that the resulting lcm divides the product. For any $b$ of our factors all at least $z\ge2b$,
$$
 \left|\frac{\prod S_i}{\prod z_i}-1\right|
 \le (1+1/z)^b-1\le 2b/z.
$$
For the last inequality bound the binomial coefficients by $b^j$ and sum a geometric series. Thus $\prod S_i\le2Q$ over the whole list, proving the first inequality.

For the second, choose any position $j$ from 1 through $m$ and split the list immediately before $z_j$. Write
$$
 a=\prod_{i<j} z_i,\quad v=\prod_{i<j} S_i,\quad
 U=\prod_{i\ge j} S_i,\qquad D_j=R-aU .
$$
We have $v\le2a$. The same comparison on the suffix yields
$$
 |D_j|\,z_j\le z_j+2(m-j+1)Q\le3mQ .
$$
Here is the reason for using a succession of splits. We know $N\mid vD_j$ since $N\mid R$ and $N\mid vU$. For the first split $D_1\ne0$ by hypothesis. For **every later split**, $a>1$ divides $Q$ and cannot divide $R$, so $D_j\ne0$ automatically. Consequently
$$
 z_j N\le v|D_j|z_j\le 6maQ\le24maMN,\qquad z_j\le K a .
$$
Multiplying $a$ by the next prime therefore takes $Ka$ to at most $(Ka)^2$. Start with $a=1$ and repeat $m$ times to get $KQ\le K^{2^m}$. $\square$

### When can the products be equal?

The exceptional equality $\prod S_i=R$ is impossible on the inert side $\epsilon=-1$. There $Q\equiv5\bmod8$, so $R=Q+1$ is divisible by 2 only once, whereas each $S_i$ is even.

On the split side, equality forces all the following.

1. Both signs $\sigma_{z_i}$ occur. With all positive signs the product is strictly smaller than $Q-1$ for $m\ge2$. With all negative signs it exceeds $Q$.
2. The number of factors $m$ is odd, hence at least 3. Indeed $3\parallel e$ by the [rank calculation](rank-obstruction.md#the-factors-2-and-3), so exactly one factor satisfies $z_i\equiv\sigma_{z_i}\bmod3$. All others satisfy $z_i\equiv-\sigma_{z_i}\bmod3$. Since $\prod_i\sigma_{z_i}=(2/Q)=1$ and $Q\equiv1\bmod3$, this gives $(-1)^{m-1}=1$.
3. We have $n^m\mid Q-1$ and $2^{m+1}\mid k+\eta$ for $n=2k+\eta$. The first assertion uses $n\mid S_i$ for all $i$. For the second, $z_i\equiv1\bmod4$ since $A_n^2\equiv-1\bmod z_i$. Thus positive signs contribute at least three powers of 2 to the valuation, and negative signs contribute one. Compare with $v_2(Q-1)=1+v_2(k+\eta)$ from the same rank calculation.

There is a direct **larger-ratio conclusion** in this exceptional case. If the [norm-7 character sum](period-gap.md#what-norm-7-adds) $C$ is nonzero, then $r=ns$, even without (H). Indeed put $E=v_n(e)$. The smaller ratio would require every $S_i$ to be divisible by $n^{E+1}$, by Theorem 2 of that note. Their product cannot have valuation $E+1$ when $m\ge2$.

Consequently a composite side passing (H) with $r=s$ must obey (4) unless it is split, satisfies the exact product equality, and has $C=0$. This argument does not dispose of that last case. If equality can be excluded for composites independently of the ratio, and no $m\ge2$ meets (3) with the measured $M$, then (H) forces **primality** and the smaller ratio.

## Testing all small primes at once

Assume $n\nmid e$ in this section. Write $b=j/e\bmod n$ using the [norm-7 prediction](norm-seven.md#the-prediction) $j=\epsilon C/2$. For any $a>0$ define
$$
 G(a)=\gcd(Q,w^{na}-1),\qquad
 J(a)=\gcd(Q,w^a-\delta^{ba}).
$$
A gcd with a quadratic element uses both its coefficients. The exponent on $\delta$ can be reduced modulo $n$.

**Theorem 3.** We have $J(a)\mid G(a)$ and
$$
 \boxed{J(a)<G(a)\quad\Longrightarrow\quad r=ns.} \tag{5}
$$
No half power or factorization of $Q$ is needed. When $G(a)=Q$ and $n\nmid a$ this is an equivalence.

**Proof.** Raising the second congruence to $n$ gives the divisibility. Suppose $r=s$. Since $s\mid T$, we have $w^T\in\langle\beta\rangle$ and its $n$th power is 1. Thus $w^T=\delta^h$ for some $h$. The [return identity](norm-seven.md#the-prediction) gives $he=Tj\bmod n$, so $u=w/\delta^b$ satisfies $u^T=1$. Also $u^n=w^n$ has order $T$. This forces $n\nmid T$, since otherwise $(u^n)^{T/n}=1$.

Modulo $G(a)$ we have $(u^a)^n=1$ and $(u^a)^T=1$. Hence $u^a=1$ there, giving $G(a)\mid J(a)$. This proves (5). If $J(a)=G(a)=Q$ then $r\mid a$. For $n\nmid a$ this excludes $r=ns$. $\square$

For the computation choose
$$
 a=\prod_{\ell\ \mathrm{prime},\ \ell\le 2\,000\,000}\ell^{v_\ell(e)}.
$$
This choice takes even the powers exceeding the cutoff when their underlying primes are small. It can exceed $A(2\,000\,000)$ in (1). Under (H), $G(a)$ consists of precisely the full powers $z^f\parallel Q$ for which **all prime divisors of $t_z$** are at most two million, by [reduction to each prime](long-orders.md#a-single-calculation-for-all-orders-with-small-prime-factors). Thus a single disagreement in that part of the modulus forces the larger ratio, whatever the other local orders do. If $G(a)=1$ the comparison alone gives no ratio.

### Examples with a disagreement

The computations below start from $n$ and the cutoff, with no divisors of $Q$ as inputs. The four examples were already covered by [two-prime witnesses](gap-pairs.txt). In all four, $G(a)$ equals the product of the two previously sampled primes and $J(a)=1$. Each sampled prime passes the local half power.

| $n$ | Bit length of $a$ | $G(a)$ |
|---:|---:|---:|
| 47,057 | 312 | 9,574,891,452,697 |
| 986,719 | 359 | 5,227,843,157,685,679,249 |
| 1,159,423 | 304 | 299,458,474,482,258,037 |
| 1,794,521 | 1,008 | 576,718,098,412,834,789 |

At $n=986\,719$ the order of $w^n$ at $z=2\,649\,105\,675\,877$ is
$$
 2\cdot29\cdot41\cdot1129=2\,684\,762>n .
$$
Even the period modulo signs there exceeds $n$. This illustrates how a large local order gets included in the joint test. The [earlier direct proof](long-orders.md#a-large-ratio-when-both-periods-are-long) of $r=ns$ also works independently of the prediction. These local passes do not establish a full pass.

### The remaining pairs through 200,000

Before the four new exclusions, the [remaining list](long-remaining.txt#L5) contained 170 pairs through $k=200\,000$. For **all 340 indices** we obtain $G(a)=1$. The products $a$ range from 4 to 997 bits. They exceed $n^2$ at 327 indices, including both sides of 157 pairs. Thus the test covers possible combinations of many primes well beyond the earlier short-period range.

For any of these indices satisfying (H), **every** $t_z$ must contain a prime $\ell>2\,000\,000$. Consequently $2n\ell\mid z-\sigma_z$, and $z>4\,000\,000n$. Under simultaneous passage the large primes on opposite sides are disjoint because [the two $e$ values have gcd 3](lift-returns.md#the-common-divisor-is-at-most-three). This conclusion uses only (H). We cannot use it to claim a failure of (H) or to infer either ratio.

### Four further exclusions

Separately we check the full half power at the lower index for four pairs. With $x$ the scalar coefficient of $w^{ne}\bmod Q$, each gives $\gcd(Q,x-1)=1$. Thus **no prime divisor** there passes the local half power.

| $k$ | Lower $n$ | Upper $n$ | Bit length of lower $Q$ |
|---:|---:|---:|---:|
| 77,295 | 154,589 | 154,591 | 196,567 |
| 77,925 | 155,849 | 155,851 | 198,169 |
| 78,339 | 156,677 | 156,679 | 199,222 |
| 78,885 | 157,769 | 157,771 | 200,611 |

With the [earlier 6,181 exclusions](large-local.md#examples-with-every-local-period-large) this gives **6,185 of 7,369** through $k=10^6$, including all 881 through $k=79\,070$. The [1,184 remaining pairs](long-remaining.txt#L9) are the suffix beginning at line 9, with 591 and 593 in classes 3 and 9 modulo 12. The first remaining $k$ is 79,071. The consecutive Lean bound is still 11,480.

## Verification and replay

[CombinedOrders.lean](CombinedOrders.lean) proves the product approximation, the inequality for each split, both numerical bounds (3) from the stated arithmetic hypotheses on the list, and the group projection in (5) from the adjusted return. The connections to the Pell groups, the rank estimates, the character argument and the asymptotic conclusions are written proofs.

[The Python checker](check_combined_orders.py) builds $a$ by enumerating primes through the cutoff, using Pell ranks to locate candidate indices and determining exact valuations by modular powering. The [GMP program](check_combined_orders.c) independently checks that $a$ has no larger prime divisor and that $e/a$ is coprime to the product of all primes through the cutoff. It then compares both coordinates in each gcd. The [356 rows](combined-orders.txt) give $n$, the bit length of $a$, the two coefficients of $w^{na}$ tagged modulo $10^9+7$, $G(a)$ and $J(a)$. The symbol Q stands for the full modulus. All gcds use the full residues. The [four half-power rows](combined-half.txt) use the [previous format](large-local.md#verification-and-replay).

From the repository root, these commands check the Lean file and nine small controls against independent two-coordinate arithmetic. Two negative controls check that changing the exponent on $\delta$ changes the second gcd and that dropping a factor of 3 from the smooth part is rejected. These commands read the larger diagnostics from disk.

~~~sh
./lab lean problems/oeis-a267297/CombinedOrders.lean
d=problems/oeis-a267297
cc -std=c11 -O3 -Wall -Wextra -Werror "$d/check_combined_orders.c" $(pkg-config --cflags --libs gmp) -o .local/check-combined
cc -std=c11 -O3 -Wall -Wextra -Werror "$d/check_large_local.c" $(pkg-config --cflags --libs gmp) -o .local/check-half
python3 -B "$d/check_combined_orders.py" --controls .local/check-combined
~~~

To recompute all 356 rows and the four full half powers, run the following after compiling both programs.

~~~sh
python3 -B problems/oeis-a267297/check_combined_orders.py --smooth .local/check-combined --half .local/check-half
~~~

**Remaining gap.** An order can lie far below $e$ while still containing powers beyond the range of (1) that would force a short return. Even if both Pell numbers are composite, we have no proof that one projected power must disagree in this range. The prime case is also unresolved.
