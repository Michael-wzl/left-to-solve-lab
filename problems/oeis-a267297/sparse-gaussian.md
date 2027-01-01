# How complicated must a new sum of two squares be?

January 1, 2027 · [Existence of an extra norm solution](extra-solutions.md) · [Clearing denominators in the original equation](sparse-cyclic.md)

The usual representations of the two Pell numbers have short formulas. One might try combining a few Pell terms, possibly at quite different indices, to produce a new one on either side or at the product. We prove a lower bound for **every** such formula, with the term indices allowed to depend arbitrarily on the pair. A second argument treats bounded sums of products of powers of arbitrary fixed algebraic numbers.

Let $k\ge7$ be odd, $p=2k-1,q=2k+1$ prime, $n=p$ or $q$. Write
$$
 \theta=\sqrt2,\quad E=\mathbb Q(\theta),\quad F=E(i),\quad
 \alpha=1+\theta,\quad\alpha^j=A_j+P_j\theta,\quad
 D=P_pP_q .
$$
For $s=\pm1$, set $L_s=P_k+iP_{k+s}$, of norm $P_{2k+s}$. The standard Gaussian integers of norm $P_n$ are the corresponding $L_s$ and its conjugate up to Gaussian units. For $D$ take independent choices at both indices and multiply, again allowing a unit. A Gaussian integer with the required norm outside this list is called extra. By [unique factorization](extra-solutions.md#the-two-integer-version), the existence of an extra representation of $D$ is exactly the question asked about the two neighbours.

## A bound with explicit constants

Use either $(M,u)=(P_n,n)$ or $(M,u)=(D,4k)$. Suppose that $Z\in\mathbb Z[i]$, $Z\bar Z=M$ and
$$
 2\theta Z=\sum_{j=1}^h c_j\alpha^{t_j},\qquad
 t_j\in\mathbb Z,\qquad c_j\in\mathbb Z[\theta,i].
$$
Write $\|c\|=\max_{\sigma:F\to\mathbb C}|\sigma c|$,
$$
 B=\sum_j\|c_j\|,\qquad
 g=\left\lfloor 2\log_\alpha\big((B^2+8)/2\big)\right\rfloor.
$$

**Theorem.** If $Z$ is extra, then
$$
 \boxed{ u\le(h+1)2^h g. } \tag{1}
$$

For example, if the two coordinates together use $m$ signed terms $P_j$ or $A_j$, we may take $h=2m$ and $B\le 2\theta m$, since
$$
 2\theta P_j=\alpha^j-(-1)^j\alpha^{-j},\qquad
 2\theta A_j=\theta(\alpha^j+(-1)^j\alpha^{-j}).
$$
Thus in this model an extra representation needs at least $\tfrac12\log_2 u-O(\log\log u)$ terms. With fixed $h$ the bound even rules out coefficients growing as any fixed power of $k$, for all sufficiently large $k$. The theorem does not bound the number of operations in a general algorithm.

## Proof

### A short relation would allow the index to vary

Taking the norm in the proposed formula gives
$$
 \left|\sum_j c_j\alpha^{t_j}\right|^2
 =8M=
 \begin{cases}
 2\theta(\alpha^u+\alpha^{-u})& (M=P_n),\\
 \alpha^u+6+\alpha^{-u}&(M=D).
 \end{cases} \tag{2}
$$
The second line follows from the first Pell formula at both odd indices and $\alpha^2+\alpha^{-2}=6$.

Expand (2), combine each pair of conjugate cross terms, and move everything to the left. Each term has a coefficient in $\mathbb Z[\theta]$ and an exponent among
$$
 t_j+t_l,\quad u,\quad -u,\quad 0 .
$$
Discard zero coefficients. The sum of the coefficient sizes, measured in the larger of the two real embeddings, is at most $B^2+8$.

Order the terms by exponent. Every gap bigger than $g$ separates two zero sums. In fact, if the lower part ends at exponent $a$ and the upper begins at $b$, the lower sum has magnitude at most $C_1\alpha^a$, where $C_1$ sums its coefficient sizes. The conjugate of the upper sum has magnitude at most $C_2\alpha^{-b}$ since $\alpha'=-\alpha^{-1}$. If the upper sum is nonzero its quadratic norm is a nonzero integer. Equality of magnitudes would force
$$
 \alpha^{b-a}\le C_1 C_2\le ((B^2+8)/2)^2,
$$
a contradiction. Cutting at all such gaps therefore leaves blocks which vanish separately.

Within every block keep the successive exponent differences fixed. This gives an integer linear system in $t_1,\ldots,t_h,u$, with right sides between 0 and $g$. Any square minor of size $a$ using only the $t$ columns has magnitude at most $2^a$. Indeed after discarding the $u$ column each row is a difference of two sums of two coordinate vectors, allowing zero vectors. The [incidence determinant argument](sparse-cyclic.md#lifting-the-two-supports) applies.

If the $u$ column is independent of the other columns, choose a nonsingular rank-size submatrix with that column and a basis of the other columns, say of size $r$. It determines the original $u$ uniquely, since we can absorb all nonbasis columns into the basis of the other columns. Cramer's rule, expanding the replaced column, gives $|u|\le rg2^{r-1}$. This proves (1) in that case.

Otherwise there is an integer homogeneous direction
$$
 (v_1,\ldots,v_h,r),\qquad 1\le r\le 2^h . \tag{3}
$$
Express the $u$ column in a basis of the other columns, taking the determinant on independent rows as denominator, then choose the sign. For rank zero use $r=1$. The direction changes every exponent in a given block by the same amount. Hence substitution
$$
 \alpha^{t_j}\longmapsto\alpha^{t_j} T^{8v_j},\qquad
 \alpha^u\longmapsto\alpha^u T^{8r}
$$
turns (2) into a Laurent polynomial identity. Conjugation fixes $T$. The factor 8 allows an even change in $k$ in both cases.

### Factoring the identity

Assume (1) fails. All the indices used in $M$ exceed $2^h$, since $g\ge3$ and $p=u/2-1$ in the product case. Set $a=4r$ for one side and $a=2r$ for the product. The standard factors varying with $k$ are
$$
 L_s(T)=
 \frac{\alpha^k(1+i\alpha^s)T^a+\alpha^{-k}(1-i\alpha^{-s})T^{-a}}{2\theta}.
$$
They specialize to $L_s$ at 1 since $k$ is odd. The deformed right side of (2) divided by 8 is the product of $L_s(T)\overline{L_s(T)}$ over the selected sides. This follows by multiplication or by substituting $T=\alpha^j$ and using $k+aj$ for infinitely many $j$.

Up to Laurent units $L_s(T)$ is
$$
 T^{2a}-i\alpha^{-(2k+s)} .
$$
This binomial is irreducible over $F$. Let $\gamma$ be a root, $d=[F(\gamma):F]$ and $\beta=N_{F(\gamma)/F}\gamma$. The element $\beta$ is a unit and
$$
 (\beta\bar\beta)^{2a}=\alpha^{-2(2k+s)d}.
$$
The totally positive unit $\beta\bar\beta$ of $E$ is an even power of $\alpha$, as [proved here](sparse-cyclic.md#why-every-lift-gives-a-reference-array). Thus $2a\mid(2k+s)d$. The index $2k+s$ is an odd prime greater than $r$, so $2a\mid d$. This proves irreducibility. The conjugates are irreducible too and all the displayed factors and conjugates are pairwise nonassociate, by their monic binomials.

Consequently
$$
 Z(T)=(2\theta)^{-1}\sum_j c_j\alpha^{t_j}T^{8v_j}
$$
is a scalar times the appropriate choice of standard factors. A Laurent monomial $T^b$ cannot remain, because conjugation fixes $T$ and the norm would acquire $T^{2b}$. The scalar $c$ has $c\bar c=1$. It lies in $\mathbb Q(i)$ by specializing at 1. It is integral away from 2 by comparing leading coefficients. Indeed all coefficients of $Z(T)$ are integral away from 2, and the leading coefficients of $L_s(T)$ are units there since $1+\alpha^{2s}=2\theta\alpha^s$. Thus $c$ is a Gaussian unit, since the unique prime above 2 in $\mathbb Z[i]$ is fixed by conjugation. This contradicts the choice of an extra $Z$ and proves (1). $\square$

## Allowing arbitrary fixed algebraic bases

**Theorem.** Fix finitely many nonzero algebraic numbers and a bound $h$. Allow $Z$ to be a sum of at most $h$ products of arbitrary integer powers of these numbers. Among genuine twin pairs, only finitely many $k$ admit **any extra** $Z$ of this form for $P_p$, $P_q$ or $D$.

This allows separate exponents chosen anew at every $k$. Fixed coefficients, signs and the imaginary unit may all be included in the list of bases. The conclusion uses a finiteness theorem and gives no last index.

**Proof.** Take a finite Galois field $L$ containing the bases and $F$. Let $\Gamma$ be the multiplicative group generated by the bases, $\alpha$ and all their conjugates. Its elements are units away from a fixed finite set $S$ of rational primes, which we enlarge to contain 2.

Suppose infinitely many distinct $k$ work. Pass to one choice of side or product and number of terms, writing $Z=\sum_j z_j$ with $z_j\in\Gamma$. Use the equations
$$
 8\sum_{j,l} z_j\bar z_l=8M,\qquad
 \sum_j z_j-\sum_j\sigma z_j=0\qquad (\sigma\in\operatorname{Gal}(L/F)),
$$
with $8M$ expanded as in (2). In each equation partition the nonzero terms into minimal vanishing subsums. There are only finitely many partitions. Moreover within each subsum there are only finitely many possible ratios to the first term. Divide by that term and apply Evertse, Schlickewei and Schmidt, [*Linear equations in variables which lie in a multiplicative group*, Theorem 1.1](https://arxiv.org/abs/math/0409604), to the remaining tuple in a finite-rank group. Minimality excludes vanishing proper subsums. Thus infinitely many solutions share all the partitions and ratios.

Compare two of these solutions, denoting the second by a superscript $*$. On $L^\times$ use the real additive function
$$
 \lambda(x)=\frac{1}{[L:E]\log\alpha}
         \sum_{\tau\in\operatorname{Gal}(L/E)}\log|\tau x| .
$$
It is invariant under $\operatorname{Gal}(L/E)$, including complex conjugation, and $\lambda(\alpha)=1$. Assign weights $\lambda(z_j^*/z_j)$ to the $z_j$ and $u^*-u$ to $\alpha^u$. All terms in each subsum receive equal total weight since their ratios are unchanged. In particular there is a real direction moving $u$ in the homogeneous equations of equal weights.

These equations have integer coefficients of exactly the form used for (3), with additional rows equating single weights. The same determinant argument gives an integer direction (3). Now $Z(T)=\sum_j z_jT^{8v_j}$ has the deformed norm, and the Galois equations ensure that **each coefficient** lies in $F$. Choose the first solution with $p>2^h$ and larger than every prime in $S$. The preceding factorization applies unchanged. This time the Gaussian scalar $c$ is integral outside $S$. At primes over $S$ the standard factors at 1 are units since every rational prime divisor of $P_n$ is at least $2n-1$ by the [order of the Pell unit](period-gap.md#setup). As $Z$ is a Gaussian integer, $c$ is integral there as well. Thus it is again a Gaussian unit, the required contradiction. $\square$

The obstruction concerns constructions with **boundedly many terms** in a fixed multiplicative group. It is consistent with every genuine pair having a new two-square representation whose arithmetic complexity grows.
