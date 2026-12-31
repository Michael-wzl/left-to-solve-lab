# Structural tests without prescribed period factors

January 1, 2027 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous result at 1301](twin-blocks.md#what-can-recur-on-the-other-side)

**Open.** We have no proof that every simultaneous half-power pass forces a larger return ratio. We do obtain an exact characterization by two solutions of a norm equation at the product of the neighbours. A pass on the inert side rules out two integer representations. Simultaneous passage rules out further representations over number fields. None of these statements needs the four period divisors at $n=1301$.

| Target | What suffices to exclude it |
|---|---|
| Half power at the inert neighbour | One of [two binary quadratic representations](binary-obstruction.md) |
| Both half powers | A [norm representation with the wrong residue modulo 7](ray-obstruction.md) at a suitable auxiliary prime |
| Both ratios 1 under both half powers | [Two solutions with incompatible character values](joint-obstruction.md), an equivalence including the exceptional indices |

## Setting

Take odd $k\ge7$ with both $p=2k-1$ and $q=2k+1$ prime. For $n=p,q$ write
$$
 \theta^2=2,\qquad (1+\theta)^i=A_i+P_i\theta,\qquad
 Q_n=P_n,\qquad \epsilon_n=(2/n),\qquad x_n=(Q_n-\epsilon_n)/2=ne_n .
$$
Use $I$ for the index with $\epsilon=-1$ and $S$ for the other. Put
$$
 D=Q_pQ_q,\quad w=(3+\theta)/(3-\theta)=(11+6\theta)/7,\quad \delta=-3-2\theta.
$$
The half-power condition (H) is $w^{x_n}=1\bmod Q_n$. The periods $r_n,s_n$ are the least positive $a$ with $w^a=\pm\delta^j$ for some $j$, and with $w^{na}=\pm1$, respectively. Both coefficients are taken modulo $Q_n$ with one global sign. [The ratio is 1 or $n$](period-gap.md#setup). A prime $Q_n$ passes (H) with ratio 1. Hence the proposed universal obstruction would settle R1.H2.

Every prime $z\mid Q_n$ is 1 modulo 4 by $A_n^2\equiv-1\bmod z$. The norm-one group at $z$ is cyclic of order $S_z=z-(2/z)$ and $\delta$ has order $n$ there. Also $Q_n\equiv1\bmod7$ by the six-step recurrence. The two Pell numbers are coprime since at any shared prime $\delta$ would have both orders.

## What each simultaneous pass must avoid

**Two integer equations.** Both
$$
 Q_I=X^2+49Y^2,\qquad Q_I^2=49U^2+2V^2
$$
must be insoluble. In fact the [binary form proof](binary-obstruction.md) shows that avoiding both is equivalent to $w$ being a fourth power in the norm-one group at every prime divisor of $Q_I$. At $k=9$ the first equation misses the obstruction and the second catches it. These tests do not estimate any period.

**One equation over a number field.** For an auxiliary prime $\ell\ge5$, $\ell\ne7$, assume
$$
 \ell^2\nmid P_{\ell-(2/\ell)}. \tag{1}
$$
Let $K_\ell$ be the fixed field in $\mathbb Q(\theta,\zeta_\ell)$ of the simultaneous substitutions $\theta\mapsto-\theta$, $\zeta_\ell\mapsto\zeta_\ell^{-1}$, for a primitive root $\zeta_\ell$. The bar below is complex conjugation. Choose a side with $\ell\nmid x_n$ or both sides if $\ell\nmid x_px_q$. Let $M$ be the product of the selected Pell numbers with all factors of $\ell$ removed. If $M>1$, (H) on the selected sides forces
$$
 \boxed{\rho\bar\rho=M^4,\quad \rho\in\mathcal O_{K_\ell}
 \qquad\Longrightarrow\qquad \Omega_\ell(\rho)=1.} \tag{2}
$$
Here $\Omega_\ell$ is the [explicit product of residues at 7](ray-obstruction.md#statement). In particular, when $M\equiv1\bmod7$ and 7 generates the nonzero residues modulo $\ell$, the conclusion is simply
$$
 \rho^{(7^{(\ell-1)/2}+1)/\ell}\equiv1\bmod 7\mathcal O_{K_\ell}.
$$

Indeed (H) and $\ell\nmid x_n$ make $w$ an $\ell$th power locally by Bézout. The same holds for $\delta$ since $n\mid x_n$. Removing powers of $\ell$ is harmless because the local power test at $\ell$ is automatic, as $\ell\nmid S_\ell$. The [odd prime theorem](ray-obstruction.md) proves that (2) is exactly the condition of local $\ell$th powers at every prime divisor. It constructs an integral witness from even one offending prime by Jacobi sums, including when the prime ideals above it are nonprincipal.

The [gcd of $x_p,x_q$ divides 3](lift-returns.md#the-common-divisor-is-at-most-three), so every auxiliary prime with (1) tests at least one side. The following choices work for **every** genuine pair, with no factors to remove.

| $\ell$ | Pell rank | Weight $W_\ell$ in the proof | $M$ | Exponent modulo 7 |
|---:|---:|---:|---|---|
| 5 | 3 | 2 | $Q_S$ | 10 |
| 11 | 12 | 10 | $D$ | 1528 |
| 97 | 48 | 71 | $D$ | $(7^{48}+1)/97$ |
| 107 | 108 | 84 | $D$ | $(7^{53}+1)/107$ |

The ranks are obtained by the Pell recurrence, and 7 has order $\ell-1$ in each row. The [weight identity](ray-obstruction.md#the-weight-is-a-pell-quotient) proves (1) from the displayed nonzero weights. To justify the moduli, $k\equiv3\bmod6$ and $5\mid P_k$, so $5\nmid A_k$ and $5\nmid P_{k\pm1}=A_k\pm P_k$. The [split exponent](rank-obstruction.md#the-two-exponents) is $A_kP_{j_S}$ with $j_S=k\pm1$. For the other rows, $\ell\mid x_n$ would give
$$
 \ell\mid P_n^2-1=P_{n-1}P_{n+1}.
$$
Thus its rank would divide $n-1$ or $n+1$, impossible for a multiple of 12 since $n\equiv5,7\bmod12$. None of the ranks divides either prime index.

### Infinitely many auxiliary primes for both sides

There are infinitely many distinct primes whose rank is a multiple of 12. For $t=2^i$ with $i\ge2$, take **any** prime divisor $\ell$ of
$$
 4A_t^2-3=A_{3t}/A_t .
$$
The equality follows by cubing, since $t$ is even. This odd integer is greater than 1, and $3\nmid A_t$ by $A_2=3$, $A_{2t}=2A_t^2-1$ for even $t$. Hence $\ell\ne3$ and $\ell\nmid A_t$. The rank divides $6t$ but does not divide $3t$ since $\ell\mid A_{3t}$. Its only possibilities are $2t$ and $6t$. Rank $2t$ would force $\ell\mid A_t$ by $P_{2t}=2P_tA_t$. Therefore the rank is exactly $6t$. These ranks are distinct multiples of 12, so these primes are distinct and none is 7, whose rank is 6.

For each such $\ell$, simultaneous (H) forces **the entire $\ell$-part** of the order of $w$ to be trivial at every $z\mid D$. This follows from the same rank argument, independently of (1). For a norm formulation even when (1) fails, use (3) of the [joint proof](joint-obstruction.md#the-test) with $N=\ell^J$, $\ell^{J+1}>D+1$, and just the coordinate $w$. Every corrected value must be 1. Indeed the ideal calculation in that proof applies unchanged, and the local calculation applies whenever $\ell\mid S_z$. For the other primes the order already has trivial $\ell$-part. For any fixed $D$ only $\ell\le D+1$ can contribute. This argument makes no infinitude assertion about (1).

## If both half powers do pass

The [first comparison](ray-obstruction.md#when-the-auxiliary-prime-is-the-pell-index) uses $\ell=n$ when $n\nmid e_n$. For all $\rho\bar\rho=Q_n^4$ the residue modulo 7 must agree with a specified linear coefficient at $n$ if $r_n=s_n$. A mismatch proves $r_n=ns_n$ even without (H). The first comparison alone may lose information when $n^2\mid S_z$.

The [joint theorem](joint-obstruction.md) captures that information. Take $N=p^{J_p}q^{J_q}$ with $n^{J_n+1}>Q_n+1$ and define $K_N$ as above. In the ordinary case $p\nmid e_p$, $q\nmid e_q$, use just the equation
$$
 \rho\bar\rho=D^4,\qquad \rho\in\mathcal O_{K_N}.
$$
Each solution gives two roots of unity by local symbols at $7,p,q$, one for $w$ and one for $\delta$. Under (H) at both indices, the larger ratio occurs on at least one side **exactly when two solutions give pairs that generate a noncyclic group**. Projected onto either index $n$, the values in this case are $n$th roots. In additive coordinates the obstruction is a nonzero two-by-two determinant. In the exceptional cases the theorem uses an additional lattice for each nontrivial ideal class and allows higher orders for the first coordinate.

For the ordinary case there is an even more specific target. The [prescribed exponent corollary](joint-obstruction.md#one-witness-with-a-prescribed-exponent-in-the-ordinary-case) turns the earlier norm-7 prediction into an equality of two finite-field residue products on every solution. One product uses only 7. The other uses the norm of an auxiliary element specified by congruences. A single violation is equivalent to a larger ratio on at least one side under the two half powers.

The point is that a disagreement at the prime divisors can always be realized by norm representations. The existence of the disagreement is still open. The field can have extremely large degree. The criterion makes no claim to a faster procedure for deciding a numerical instance.

## Direct checks and limits

**Three explicit integral witnesses.** The [coefficient file](ray-witnesses.txt) records $\ell,z$ and the coefficients of $\alpha$ in ascending powers of $X=\zeta_{8\ell}$, reduced modulo $\Phi_{8\ell}(X)=\sum_{i=0}^{\ell-1}(-1)^i X^{4i}$. In each case $\alpha$ is fixed by the four automorphisms fixing $K_\ell$ and $\alpha\bar\alpha=z^4$ exactly. Put $\rho=(M/z)^2\alpha$.

| $k$ | $\ell$ | $M$ | $z$ | Discrepancy |
|---:|---:|---|---:|---|
| 15,435 | 5 | $Q_{30871}$ | 1,234,841 | Coefficient of $X$ in $\rho^{10}$ modulo 7 is 1 instead of 0 |
| 141 | 11 | $Q_{281}Q_{283}$ | 9,198,817 | Coefficient of $X$ in $\rho^{1528}$ modulo 7 is 1 instead of 0 |
| 9 | 17 | $Q_{17}$ | 137 | In [comparison (9)](ray-obstruction.md#when-the-auxiliary-prime-is-the-pell-index) the first differing coefficients are 0 and 5 at $X$ |

In the third row $\zeta=X^8$, $\theta=X^{17}+X^{-17}$ and $X\mapsto2$ modulo 17 give $d(\rho)=15$. The comparison uses power $(7^8+1)/17$ on both sides of $\rho$ versus $R_0^{15}$, clearing the denominator before comparison. The checker also constructs [a witness at level $19^2$](joint-obstruction.md#consequences-and-a-check-on-the-higher-powers) and checks five Jacobi products over quadratic residue fields, including a case where 7 is not primitive modulo $\ell$.

**How much do the tests see?** The [checker](check_ray_obstruction.py) reads eight earlier lists of divisors and verifies 9,160 distinct triples $(k,n,z)$ covering 5,286 values of $k$. It evaluates local power conditions at these recorded primes, using the proven equivalences to infer existence of norm witnesses. It does not enumerate number fields for this count.

| Test | Distinct $k$ with a witness |
|---|---:|
| Either binary form | 2,664 |
| Fixed odd primes $5,11,97,107$ on the stated moduli | 1,424 |
| Union of those two rows | 3,481 |
| All eligible odd primes found in the local group orders | 4,331 |
| Last row together with the binary forms | 4,922 |

The larger search uses the prime divisors $\ell\ge5$, $\ell\ne7$, of $S_z/(2n)$ satisfying (1) and $\ell\nmid x_n$. There are 1,681 distinct detecting primes. These are previously excluded pairs selected by availability of known divisors. The counts give neither new coverage nor a population estimate.

**A limit of the fixed list.** At $k=15$ we have $P_{29}=44560482149$ prime and $P_{31}=61\cdot1301\cdot3272609$. Both sides pass every fixed test in the table of four auxiliary primes and both binary forms are absent. This checks all prime divisors, so the equivalences rule out any witness to those fixed tests. But (H) fails at 31. The auxiliary prime 3299 detects the failure at 3272609. There is no simultaneous pass here.

## Three additional exclusions

Starting with the [1,158 previous cases](blocks-remaining.txt), the [multiplier search](scan_factors.c) between $2^{29}$ and $2^{30}$ on 187 of them with $200000<k\le340000$ produced [three witnesses](ray-factors.txt). The verification uses only these divisors.

| $k$ | $n$ | Prime $z\mid Q_n$ | Witness against (H) | $b$ |
|---:|---:|---:|---|---:|
| 239121 | 478243 | 447211544882633 | $Q_n=X^2+49Y^2$ | 397769 |
| 305535 | 611071 | 463625272658857 | $\ell=11$ at $D$ | 290654 |
| 324171 | 648341 | 352220267969993 | $Q_n=X^2+49Y^2$ | 369559 |

In the first and last rows take $(u,v)=(1338923,-21104948)$ and $(18762283,-443852)$ respectively. The checker verifies $u^2+v^2=z$ and evaluates the integer representation directly from
$$
 X+7iY=\frac{(u-iv)^2}{z}\big(P_k+i(A_k+(n-2k)P_k)\big).
$$
In the middle row $11\mid z-1$ and $w^{(z-1)/11}\ne1\bmod z$. This proves existence of the forbidden norm representation by the Jacobi sum argument without computing that large sum.

Independently, all three give the **larger ratio**. With $m=S_z/n$ and $b=j/e_n\bmod n$ from the [norm-7 prediction](norm-seven.md#the-prediction), the checker verifies $n\nmid e_n$, $w^{nm}=1$ and $w^m\ne\delta^{bm}\bmod z$. Apply the [local comparison](combined-orders.md#testing-all-small-primes-at-once).

The cumulative total is **6,214 of 7,369** genuine pairs through $k=10^6$, including all 975 through $90{,}374$. The [1,155 unresolved pairs](ray-remaining.txt) start at $90{,}375$. The new checks update the previous list. They do not re-prove every historical exclusion. An entry on the list is not evidence that either half power passes.

## Replay and formal scope

From the repository root, the last command additionally regenerates the three saved coefficient rows from the defining Jacobi sums.

~~~sh
d=problems/oeis-a267297
./lab lean "$d/RayObstruction.lean"
python3 -B "$d/check_ray_obstruction.py"
python3 -B "$d/check_ray_obstruction.py" --regenerate
~~~

[RayObstruction.lean](RayObstruction.lean) verifies the rank exclusion given the rank divisibility, Bézout extraction, the two-digit threshold in the valuation proof, the four displayed weights, elementary identities for the binary forms, the effect of a coprime exponent on a cyclic subgroup, and the common-slope criterion in field coordinates. The reciprocity, prime ideal, Jacobi sum and global cyclicity arguments are written proofs. The arithmetic checks and search coverage are separate from Lean.
