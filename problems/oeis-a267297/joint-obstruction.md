# Two witnesses for a larger ratio at the product of the Pell numbers

January 1, 2027 · [Overview and checks](universal-tests.md) · [Jacobi sums and the first test](ray-obstruction.md)

Assume the two half powers pass. We give a single norm equation at the product of the two Pell numbers. **A larger ratio occurs if and only if two solutions give character values that generate a noncyclic group.** The test uses no prescribed prime factors of the periods or the Pell numbers. We have no proof that these two solutions must exist.

The basic case uses ordinary algebraic integers. For exceptional indices we allow solutions in a finite list of fractional ideals. This covers vanishing predictions, repeated prime factors of the Pell numbers and arbitrarily high powers of an index dividing a local group order. The price is the degree of the number field, which can be enormous.

## The test

Let $k\ge7$ be odd, $p=2k-1,q=2k+1$ prime. Use $\theta^2=2$, $(1+\theta)^i=A_i+P_i\theta$, $w=(3+\theta)/(3-\theta)$ and $\delta=-3-2\theta$. Put
$$
 Q_n=P_n,\quad x_n=(Q_n-(2/n))/2=ne_n,\qquad D=Q_pQ_q .
$$
At either $n=p,q$, the two periods $r_n,s_n$ are the least positive $a$ with $w^a=\pm\delta^b$ for some $b$, and with $w^{na}=\pm1$, respectively, modulo $Q_n$. The sign is global. The half power (H) is $w^{x_n}=1\bmod Q_n$.

Choose $J_n\ge1$ so that
$$
 n^{J_n+1}>Q_n+1.
$$
It suffices more generally that $J_n\ge v_n(S_z)$ at every prime $z\mid Q_n$, where $S_z=z-(2/z)$. Set
$$
 N=p^{J_p}q^{J_q},\qquad
 F=\mathbb Q(\theta,\zeta_N),\qquad K=F^{\langle\tau\rangle},
 \qquad \tau(\theta)=-\theta,\quad \tau(\zeta_N)=\zeta_N^{-1}.
$$
Here $\zeta_N$ is primitive and the bar denotes complex conjugation. As in the [prime case](ray-obstruction.md#statement), $[K:\mathbb Q]=\varphi(N)$ and $b\in(\mathbb Z/N)^\times$ acts by $\sigma_b$ fixing $\theta$ and raising $\zeta_N$ to $b$. Each $z\mid Q_n$ is at least $2n-1$ since $2n\mid S_z$. In particular $D$ is coprime to $14N$.

For $u=w,\delta$ use
$$
 L_u(\rho)=\prod_{\mathfrak P\mid 7N}
       [u,\rho]_{\mathfrak P,N}^{-1}\in\mu_N
$$
over the completions of $F$. These are norm residue symbols with arithmetic Frobenius for a uniformizer in the second slot. We evaluate on $\rho\in K^\times$ that are units at all displayed places.

**Ordinary case.** If $p\nmid e_p$ and $q\nmid e_q$, solve
$$
 \boxed{\rho\in\mathcal O_K,\qquad \rho\bar\rho=D^4.} \tag{1}
$$
For each solution take the pair
$$
 \big(L_w(\rho),L_\delta(\rho)\big)\in\mu_N^2 . \tag{2}
$$

**General case.** For each ideal class of $K$ take one integral representative $\mathfrak b$ prime to $14ND$, choosing $\mathcal O_K$ for the identity. Such representatives exist by approximation. In each class use
$$
 \rho\in\mathfrak b\bar{\mathfrak b}^{-1},\qquad \rho\bar\rho=D^4. \tag{3}
$$
Multiply the two coordinates in (2) by $\chi_w(\mathfrak b)^{-2}$ and $\chi_\delta(\mathfrak b)^{-2}$ respectively, with
$$
 \chi_u(\mathfrak a)=\left(\frac{u}{\mathfrak a\mathcal O_F}\right)_N
$$
the power residue symbol. At a prime of residue size $Z$ the symbol is the root of unity reducing to $u^{(Z-1)/N}$. The corrections depend only on the chosen representatives. The list is finite by finiteness of the ideal class group and because the absolute values of all conjugates of $\rho$ are $D^2$ in a fixed lattice.

**Theorem.** Under (H) at both indices, $r_n=ns_n$ for at least one $n$ if and only if two of the resulting pairs generate a noncyclic subgroup of $\mu_N^2$. The general case works for every pair. For testing an individual index $n\nmid e_n$, the ordinary case already suffices on projecting to the $n$-primary part, even if the other index is exceptional.

The same assertion holds **without (H)** for a single side by taking $D=Q_n$ and $N=n^{J_n}$ throughout. No simultaneous hypothesis is needed in that version.

### What information enters a test

By the global product formula,
$$
 L_u(\rho)=\chi_u((\rho)). \tag{4}
$$
Indeed $u$ is a unit away from 7, and away from $7N$ the symbol evaluates using the valuation of $\rho$ in the second slot. See the [reciprocity references](ray-obstruction.md#removing-the-contribution-at-the-auxiliary-prime). Formula (4) uses fractional principal ideals as well. In particular the left side depends only on the local reductions of $\rho$ modulo
$$
 7,\quad p^{J_p+1},\quad q^{J_q+1}.
$$
At 7 this follows from Hensel lifting since $7\nmid N$. At $n\mid N$, $1+n^{J_n+1}\mathcal O$ consists of $N$th powers in the local field. In fact $(1+n^i a)^n\equiv1+n^{i+1}a\bmod n^{i+2}$ for $i\ge1$, giving successive lifting, and powers prime to $n$ are invertible on principal units. This argument uses rational powers of $n$ even in ramified fields. It gives a finite criterion, with no claim that enumeration or symbol evaluation is fast.

## Proof

### The characters retain the entire relevant part of the local orders

For $n=p$ or $q$ write $\pi_n$ for projection onto the $n$-primary component of a finite abelian group. For a prime ideal $\mathfrak z$ of $K$ above a prime $z\mid Q_n$, the homomorphism
$$
 u\bmod z\longmapsto\pi_n\chi_u(\mathfrak z)
$$
on norm-one residues is faithful on the $n$-primary part. For this assertion use the local power formula on residues, with the two quadratic evaluations related by inversion.

To see this put $d=v_n(S_z)\ge1$. The residue degree $f$ of $z$ in $F$ is the least common multiple of the order of $z$ modulo $N$ and its quadratic residue degree. Its $n$-valuation is $J_n-d$. Indeed $z\equiv(2/z)\bmod n^d$ with exact valuation, so lifting the exponent gives this valuation for the order modulo $n^{J_n}$. The other index $m$ contributes no factor of $n$ since $n\nmid m(m-1)$ for twins greater than 3. Thus $v_n(z^f-1)=J_n$ and $(z^f-1)/N$ is prime to $n$. Evaluation at one prime of $F$ preserves the order of the $n$-part. If two primes of $F$ occur over $\mathfrak z$, their symbols agree because $\tau$ inverts both the input and the roots of unity. Squaring also preserves the order. This proves the assertion.

At a prime over the other $Q_m$ both projected characters are trivial. Indeed $\delta$ has order $m$ there, and (H) bounds the order of $w$ by $x_m$, which is prime to $n$ by the [exponent gcd](lift-returns.md#the-common-divisor-is-at-most-three). This is where simultaneous passage is used.

### How the norm equation recovers the characters

Let $B$ be the subgroup generated by
$$
 c(\mathfrak z)=\big(\chi_w(\mathfrak z),\chi_\delta(\mathfrak z)\big),
 \qquad \mathfrak z\mid D .
$$
We show that the pairs from (3) generate **exactly** $B$. By (4) and $c(\bar{\mathfrak b})=c(\mathfrak b)^{-1}$, the corrected pair of a solution is $c(\mathfrak a)$ for
$$
 \mathfrak a=(\rho)\bar{\mathfrak b}/\mathfrak b,\qquad
 \mathfrak a\bar{\mathfrak a}=(D^4).
$$
This ideal is integral by (3) and is therefore supported over $D$. Conversely, for any $\mathfrak z\mid D$ choose $\mathfrak b$ in its inverse class, and write $\mathfrak z\mathfrak b=(\gamma)$. Then
$$
 \rho=D^2\gamma/\bar\gamma,\qquad
 \mathfrak a=(D^2)\mathfrak z/\bar{\mathfrak z}
$$
give a solution. Its corrected pair is $c(\mathfrak z)^2$ since conjugation fixes rational ideals and $N$ is odd. These squares generate $B$.

### Why the ordinary equation suffices when the Pell quotient is nonzero

Fix $n\nmid e_n$ and $z\mid Q_n$. Put $d=v_n(S_z)$, $R=n^d$ and use $K_R=\mathbb Q(\theta,\zeta_R)^{\langle\tau\rangle}\subset K$. The prime $z$ splits completely in $K_R$ since its Frobenius is indexed by $(2/z)z\equiv1\bmod R$. Let $\mathfrak z_R$ be the prime below $\mathfrak z$.

First, extending $\mathfrak z_R$ back to $K$ retains a generator of $\langle\pi_n c(\mathfrak z)\rangle$. The residue degree in $K$ has $n$-valuation $J_n-d$ by the previous calculation since $[F:K]=2$. The extension degree $[K:K_R]$ has exactly the same $n$-valuation. The number of primes in $\mathfrak z_R\mathcal O_K$ is therefore prime to $n$. They are conjugate by automorphisms indexed by $b\equiv1\bmod R$. As $c(\sigma_b\mathfrak z)=c(\mathfrak z)^b$ and the $n$-part has order at most $R$, all projections agree.

Next apply the [Jacobi sum construction and valuation formula (6)](ray-obstruction.md#why-a-single-local-failure-supplies-an-integral-witness) with $8R$ in place of $8\ell$. Here are the details relevant to this change. The map on units $a\mapsto a(2/a)\bmod R$ still has kernel of order four and exponent two by the Chinese remainder theorem. Hence the degree over $z$ in $\mathbb Q(\zeta_{8R})$ is 1 or 2. The character of order $8R$ and its square are nontrivial. The digit calculation in (6) uses only this degree and $8R\mid z^f-1$ for the degree $f$ there. It yields an algebraic integer $\alpha\in K_R$ with $\alpha\bar\alpha=z^4$, for which
$$
 \pi_n c((\alpha)\mathcal O_K)
  =\pi_n c(\mathfrak z_R\mathcal O_K)^{W_R},\qquad
 W_R=\sum_{\substack{1\le a<4R\\(a,2n)=1}}(2/a)a^{-1}\bmod R .
$$
Indeed the conjugate ideal exponents are the counts in (6) and the character exponents are the inverse indices modulo $R$. Reducing $W_R$ modulo $n$ gives $W_n$. Each complete block of length $8n$ cancels by pairing $a$ and $8n-a$ modulo the block, leaving a block of length $4n$. By [the Pell quotient identity (8)](ray-obstruction.md#the-weight-is-a-pell-quotient), $W_n\ne0$ since $n\nmid e_n$.

Thus $\rho=(D/z)^2\alpha$ in (1) gives a generator of the desired projected subgroup. This works at every $z\mid Q_n$ and all other primes contribute trivially to this projection. It proves that (2) generates the full projection of $B$. It also explains the use of the power **four**, independent of both indices, their local valuations and the class numbers.

### Cyclicity and the two witnesses

The projection $\pi_n B$ lies in $\mu_{n^{J_n}}\times\mu_n$. Its second coordinate has order $n$ because $\delta$ has order $n$ at every $z\mid Q_n$. Let the first coordinate group have order $n^h$. By faithfulness this is the order of the $n$-part of $w$ modulo $Q_n$. Lifting to powers of each $z$ leaves that part unchanged since the kernel is a $z$-group.

If $h=0$ the projection is cyclic and the orders of $w$ and $\delta$ modulo $Q_n$ are coprime. Otherwise the projection is cyclic precisely if some common $b\in\mathbb F_n^\times$ satisfies
$$
 X^{n^{h-1}}=Y^b\qquad\text{for every }(X,Y)\in\pi_n B . \tag{5}
$$
In a cyclic group the first coordinate of maximal order generates the coordinate group, and the second coordinate is a surjective homomorphism from it to $\mu_n$. Conversely (5) determines $Y$ from $X$. Faithfulness identifies (5) with
$$
 \big(\pi_n w\big)^{n^{h-1}}=\delta^b\bmod Q_n .
$$
This says precisely that the unique subgroup of order $n$ generated inside $\langle\pi_n w\rangle$ contains $\delta$. Thus in both cases cyclicity is equivalent to cyclicity of $\langle w,\delta\rangle$ modulo $Q_n$, hence to $r_n=s_n$ by the [single-side argument](twin-blocks.md#removing-one-component-from-both-ratios).

Finally, if $\pi_n B$ is noncyclic, choose a solution whose first coordinate has maximal order $n^h$ in this projection. Some second solution is outside the cyclic subgroup it generates. These two projected pairs cannot generate a cyclic group because their exponent is at most $n^h$ and they already generate more than $n^h$ elements. The converse follows since subgroups of cyclic groups are cyclic, and a finite abelian group is cyclic if all its primary parts are. This proves the theorem. $\square$

## One witness with a prescribed exponent in the ordinary case

In the ordinary case there is a sharper way to state the test. It uses only finite-field power residues. Assume (H) at both indices and $n\nmid e_n$ for $n=p,q$. Use $N,K,F$ and the integral solutions of (1) above.

For $t^2=-3$ let $y_n,v_n$ be the coefficients of $\theta,t$ in $(3+\theta)^{n^2-1}$ and $(2+t)^{n^2-1}$, respectively, each divided by $n$ and taken modulo $n$. Define a **single prescribed exponent** $H_0\bmod pq$ by
$$
 H_0\equiv\frac{-3v_n}{2\epsilon_n e_n}\bmod n,\qquad n=p,q,\qquad \epsilon_n=(2/n).
$$
Choose any positive integer $c\equiv1\bmod 14D$, $c\equiv0\bmod pqN$. For $s=3,c$ set
$$
 B_s(\rho)=\prod_{\mathfrak P\mid(s+\theta)}
   \left(\frac{\rho}{\mathfrak P}\right)_N^{v_{\mathfrak P}(s+\theta)}
$$
over primes of $F$. Thus $B_3$ uses only primes over 7. The other product uses primes over divisors of the explicitly chosen $c^2-2$. Neither needs primes over $D$.

**Corollary.** Both ratios are 1 if and only if
$$
 \boxed{ B_3(\rho)=B_c(\rho)^{H_0}
       \qquad\text{for every }\rho\in\mathcal O_K,\quad \rho\bar\rho=D^4 .} \tag{6}
$$
Thus **one** violation suffices. There is no assumption that either $v_n$ is nonzero. The same statement works at one index alone with $D=Q_n$, $N=n^{J_n}$ and $pq$ replaced by $n$.

**Proof.** Define $B\bmod pq$ by $B\equiv(y_n-3v_n)/(2\epsilon_n e_n)\bmod n$. By the [norm-7 prediction](norm-seven.md#the-pair-and-the-first-return), if both ratios are 1, the $n$-part of $w$ equals $\delta^B$ on $Q_n$. Indeed (H) gives $s_n\mid e_n$, so $r_n=s_n$ implies $w^{e_n}=\pm\delta^j$. Raising to the odd power $n$ forces the positive sign and the prediction gives $j\equiv Be_n\bmod n$. The reverse implication follows from cyclicity. By local faithfulness and generation by the pairs (2), this is equivalent to
$$
 L_w(\rho)=L_\delta(\rho)^B
$$
for every solution of (1). Here $L_\delta(\rho)$ has order dividing $pq$.

Choose a common integer $a$ so that $w\delta^a$ is locally an $N$th power above both indices. To justify existence, the [quotient identities](integral-quotient.md#the-difference-of-two-quotients) give, modulo $n^2$,
$$
 w^{n^2-1}\equiv1+2ny_n\theta,\qquad
 \delta^{n^2-1}\equiv1+4n\epsilon_n e_n\theta .
$$
Start with $a\equiv-y_n/(2\epsilon_n e_n)\bmod n$. Given $(w\delta^a)^{n^2-1}\equiv1\bmod n^{i+1}$ for $i\ge1$, the next digit is a multiple of $\theta$ by the norm. Adding a multiple of $n^i$ to $a$ changes that digit by the same multiple of $4\epsilon_n e_n\theta$ in units of $n^{i+1}$. This gives a unique lift modulo $n^{J_n}$ attaining 1 modulo $n^{J_n+1}$. Combine the two lifts by CRT. Since the other twin prime does not divide $n^2-1$, this exponent is coprime to $N$. The local lifting argument after (4) now applies to $w\delta^a$ itself.

For $\eta=(c+\theta)/(c-\theta)$, one has $\eta\equiv\delta\bmod D$ and $\eta\equiv-1\bmod pqN$. Thus $\eta$ is locally an $N$th power at the indices as well. For $s=3,c$ the ideals of $s+\theta$ and $s-\theta$ are coprime, since $s$ is odd and their common prime divisors would divide $2\theta$. The product formula with the same pairing by $\tau$ as in [the prime calculation](ray-obstruction.md#removing-the-contribution-at-the-auxiliary-prime) gives
$$
 L_w(\rho)L_\delta(\rho)^a=B_3(\rho)^2,\qquad
 L_\delta(\rho)=\chi_\eta((\rho))=B_c(\rho)^2 .
$$
The equality using $\eta$ holds since $(\rho)$ is supported over $D$. Squaring is invertible on $\mu_N$, and $B_c$ has order dividing $pq$. Now $a+B\equiv H_0\bmod pq$, proving (6). $\square$

The auxiliary integer $c$ may be large and need not have an easily handled norm. Its purpose is to express the second character without local symbols at ramified primes. The checker verifies the simultaneous lifting and the exponent formula at $k=9,21,51,651$, including the side $n=1301$. These computations concern the coefficients in the criterion. They do not assume simultaneous (H) in those examples.

## Consequences and a check on the higher powers

When $n\nmid e_n$ and (H) holds on a side, $h\le1$. Thus noncyclicity on that side means two solutions give linearly independent pairs of $n$th roots of unity. One can test (5) directly by powering. A failure of the [first comparison (9)](ray-obstruction.md#when-the-auxiliary-prime-is-the-pell-index) already suffices. For a single side with $n\nmid e_n$, the full test above removes the converse restriction $n^2\nmid S_z$ in that comparison.

To see the difference between the levels, take $Q_{19}=37\cdot179057$ and the **modified input** $u=w^{19}$. It is a 19th power at both primes. At 37 it has order prime to 19, since $S_{37}=38$. But
$$
 S_{179057}=19^2\cdot496,\qquad
 u^{496}=19601+13860\theta\ne1\bmod179057 .
$$
Thus $u$ has a nontrivial 19-part only at the second prime, while $\delta$ has order 19 at both. The first power characters of $u$ are all trivial. The next level detects a noncyclic group. This example illustrates the local information loss and makes no simultaneous-pass claim for the original input.

The [checker](check_ray_obstruction.py) constructs the higher witness explicitly. For $z=179057\equiv1\bmod (8\cdot361)$, it forms $\alpha$ at $R=361$ and verifies $\alpha\bar\alpha=z^4$ over the integers. Let $Y=N_{K_{361}/K_{19}}(\alpha)$. Then
$$
 \chi_{w^{19},361}((\alpha))=\chi_{w,19}((Y)).
$$
This is the power residue formula on the split primes over $z$, since raising a 361st power symbol to 19 gives the 19th power symbol and the relative norm groups those primes. The factor $\delta$ used in the [twist at 19](ray-obstruction.md#removing-the-contribution-at-the-auxiliary-prime) has trivial 19th power symbol there, as $19^2\mid S_z$. So (2) of that note detects the right side. Computing it on $Y$ modulo 7 in $\mathbb Z[X]/\Phi_{152}(X)$ gives coefficient 3 at $X^8$ instead of 0. Testing the full polynomial ring is valid because $\Omega$ is trivial at one prime over $3+\theta$ if and only if it is trivial at all of them, and $\tau$ interchanges the two sets of primes over 7 while fixing the expression.

For the second witness take the Jacobi product at $R=19,z=37$, already in $K_{19}$. Its projection for $\delta$ is nontrivial by the unit weight argument, while its projection for $u$ is trivial. In each case multiply the product by $(Q_{19}/z)^2$ to give norm $Q_{19}^4$. The two pairs for $u$ generate a noncyclic group. For the original $w$ the projection at 179057 has order $19^2$, and the $\delta$ coordinate at 37 still prevents (5).

The theorem supplies a target for a universal obstruction. It does not produce two independent values for every genuine pair. If both Pell numbers were prime, both projected groups would be cyclic and all the required proportionalities would hold.
