# Clearing the denominators of a Pell norm solution

January 1, 2027 · [The existence question](extra-solutions.md) · [The first-level count](correlation-tests.md#how-many-solutions-are-already-accounted-for)

Put $\theta=\sqrt2$, $E=\mathbb Q(\theta)$, $\alpha=1+\theta$, $\delta=-\alpha^2$, and let $Q=P_n$ for a prime index $n$ of a genuine twin pair. Use the ring
$$
 \mathcal A=E[T]/(T^n-1),\qquad v^*(T)=v(T^{-1}).
$$
The involution $*$ fixes the coefficients. Write $|v|_0$ for the number of nonzero coefficients in positions $0,\ldots,n-1$. Our normalized arrays $f$ satisfy
$$
 f\in\mathbb Z[\theta][T]/(T^n-1),\quad
 f(1)=Q,\quad f f^*=Q^2,\quad f^*=f^{\tau_2},
$$
where the last symbol means change $\theta$ to $-\theta$ in the coefficients. These are exactly the [arrays of the earlier count](correlation-tests.md#the-missing-array), up to the choice of notation. The reference arrays have the form
$$
 Q\prod_{j=1}^{(n-1)/2} U_j^{m_j},\qquad
 U_j=T^j\frac{1-\delta T^{-j}}{1-\delta T^j},\qquad m_j\in\{-1,0,1\}. \tag{1}
$$
The denominators are invertible in $\mathcal A$. These formulas agree with evaluation at a primitive $n$th root and at 1, which determines the entire array. In particular, an **extra** array means one outside (1).

## A support bound after clearing denominators

Choose *any* list $j_1,\ldots,j_s$ of nonzero residues modulo $n$, even with repetitions. Define
$$
 B=\prod_{a=1}^s (1-\delta T^{j_a}),\quad
 b=|B|_0=\#\left\{\sum_{a\in I} j_a\bmod n:I\subseteq\{1,\ldots,s\}\right\}.
$$
The equality holds because $-\delta>0$. For $s=0$ use $B=1$.

**Theorem.** Every extra $f$ satisfies
$$
 \boxed{ n\le 2^{|fB|_0+b-2}.} \tag{2}
$$
In particular a single denominator $1-\delta T^j$ cannot leave a numerator with fewer than $\lceil\log_2 n\rceil$ terms. In contrast $QU_j$ has a two-term numerator with that denominator.

The proof uses a form of rectification, meaning lifting additive relations among residues to exact relations among integers. See Lev, [*The rectifiability threshold in abelian groups*](https://doi.org/10.1007/s00493-008-2299-8), for the general subject. We need two separately labelled supports and a lift reducing to the original residues. Here is the full argument.

### Lifting the two supports

Write $G=fB$, $h=|G|_0$. We have $GG^*=Q^2BB^*$. Translate the positions of $G$ by a common shift to put one of them at 0. This leaves its product unchanged. Keep the position 0 of $B$ fixed as well. Label the positions of the two lists by variables $X_i,Y_j$, with separate labels even for coincidences between lists. Set the two chosen variables to 0. For **all** equalities between two within-list differences modulo $n$ impose the analogous homogeneous integer equation. For instance a cross comparison has row
$$
 X_i-X_{i'}-Y_j+Y_{j'}=0 .
$$
There are $h+b-2$ free positions. Any $r$-row square minor of this matrix has absolute value at most $2^r$. Indeed each row is a sum of two directed incidence rows, each a difference of two coordinate vectors with some columns possibly removed. Expand by multilinearity. Every resulting determinant is 0 or $\pm1$. Expand along a row with at most one entry, or, if none, use the zero row sums.

If $n>2^{h+b-2}$, a maximal nonzero minor is invertible modulo $n$. Choose its columns as pivots. Lift the free variables arbitrarily to integers and solve the independent equations over $\mathbb Q$. The denominators divide the minor, and the solution reduces to the given positions. Multiply all coordinates by an integer divisible by that minor and congruent to 1 modulo $n$. This gives an integral lift of all equations. Rank zero needs no pivots. Different residues still have different lifts.

In particular the lifted position of a subset sum in $B$ is the sum of the lifts $J_a$ of its individual entries. This follows by successively adding one entry, using the preserved differences to 0. Thus the lifted denominator is exactly
$$
 \widetilde B=\prod_a(1-\delta T^{J_a}).
$$
The lifted numerator $\widetilde G$ uses the unchanged coefficients. At each difference the same products of coefficients occur on each side as before. Therefore
$$
 \widetilde G\widetilde G^*=Q^2\widetilde B\widetilde B^*
 \quad\text{in } E[T,T^{-1}]. \tag{3}
$$

### Why every lift gives a reference array

Each $1-\delta T^J$ with $J\ne0$ is irreducible in this Laurent ring. Here are the field details. Every totally positive unit in $\mathbb Z[\theta]$ is an even power of $\alpha$. Such a unit has norm 1, and the least one greater than 1 is $3+2\theta$, by $x^2-2y^2=1$. Division by its powers proves the assertion.

It suffices to prove $X^r-\delta$ irreducible for $r=|J|$, by inverting the variable if necessary. Let $\gamma^r=\delta$ and $d=[E(\gamma):E]$. If $r$ is odd then $\beta=N_{E(\gamma)/E}\gamma$ is a unit with $\beta^r=(-\alpha^2)^d$. Since $\beta^2$ is totally positive, $r\mid 2d$, so $d=r$. If $r$ is even, $\gamma^{r/2}=\pm i\alpha$ and $E(\gamma)$ contains $E(i)$. Taking the norm $\beta$ now to $E(i)$ gives
$$
 (\beta\bar\beta)^{r/2}=\alpha^{2[E(\gamma):E(i)]}.
$$
The unit $\beta\bar\beta$ is totally positive, so $r/2$ divides the relative degree. Again $d=r$.

By unique factorization, $\widetilde G$ in (3) is obtained by choosing for each factor of $\widetilde B$ either that factor or its inverse-variable version, then multiplying by $cT^a$. Indeed the total multiplicity at each pair of inverse-variable primes is fixed by (3). The pairs are distinct for different absolute exponents by degrees and constant terms, and the two elements of each pair are nonassociate since $\delta^2\ne1$. Evaluation at 1 gives $c=Q$.

After reduction modulo $T^n-1$, undo the initial translation and divide by $B$. We have
$$
 f=QT^u\prod_{j=1}^{(n-1)/2} U_j^{m_j}\qquad(m_j\in\mathbb Z).
$$
Each $U_j$ is fixed by simultaneously negating $\theta$ and inverting $T$. The same holds for $f$, so $2u=0\bmod n$ and the monomial disappears. Finally $|m_j|\le1$. At $\zeta_n$ the ideals $(\delta-\zeta_n^r)$ for $1\le r<n$ are pairwise coprime and nontrivial, with product $(Q)$, as in the [reference proof](correlation-tests.md#proof-of-the-count). At the two corresponding ideals the exponents in $f(\zeta_n)$ are multiplied by $1+m_j,1-m_j$ relative to those in $Q$. Both must be nonnegative. This proves (1) and hence (2). $\square$

## Two consequences

**Editing a reference array.** Suppose $f$ differs in $t$ positions from a particular reference array $f_0$. For each nonzero $m_j$ of $f_0$ put $m_j\cdot j$ in the list of denominator exponents. The product $f_0B$ has exactly $b$ terms because the reversed subset sums are negatives of the original ones, up to translation. Since $|(f-f_0)B|_0\le tb$, an extra array must satisfy
$$
 n\le 2^{(t+2)b-2}.
$$
This excludes any fixed number of changes to a reference using a bounded number of factors, for all sufficiently large indices. The bound weakens when $b$ grows.

**Dividing out arbitrarily many reference factors.** For *any* integers $m_j$, put $g=f\prod U_j^{m_j}$ in the rational coefficient ring. For an extra array,
$$
 |g|_0\ \ge\ 1+2\big(\lfloor\log_3 n\rfloor+1\big).
$$
Indeed $gg^*=Q^2$, and the support is symmetric. A single position would give $g=Q$ by symmetry and normalization, forcing $f$ into (1) by integrality. Otherwise a uniquely represented difference of the support must be nonzero, and its coefficient in $gg^*$ could not vanish. Apply Do Duc and Schmidt, [*Unique Differences in Symmetric Subsets of* $\mathbb F_p$](https://arxiv.org/abs/1902.05195). They prove that a symmetric set with at most $2\log_3 n$ nonzero elements has a unique difference. The position 0 is present as well. In fact $QU_j^{\pm1}$ is an integral array by the reference construction, so the coefficients of $g$ lie in $\mathbb Z[\theta,1/Q]$. The sum is $Q$, while each pair of opposite coefficients adds to twice an element of $\mathbb Z[1/Q]$. Hence the coefficient at 0 is odd in this localization.

These are restrictions on *any* additional array. They do not generate one. The [two-integer formulation](sparse-gaussian.md) supplies a separate restriction on proposed constructions using the two neighbours together.
