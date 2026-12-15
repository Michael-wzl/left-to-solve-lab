# Pell divisors beyond the first two tests

December 15, 2026

R1.H2 asks whether $P_{2k-1}$ and $P_{2k+1}$ can both be prime at an odd $k\ge7$. Put $p=2k-1$ and $s=2k+1$. We need only consider ordinary twin primes $p,s$, which force $k\equiv3\pmod6$. Our preceding tests find a factor when $4k+1$ is prime, or when $12k-7$ is prime and a particular cubic has a root. [Official question](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Preceding tests](odd-indices.md) · [Discussion note #2664060](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2525888)

A single polynomial criterion now covers **every multiplier** in the possible prime factors $mn\pm1$ of $P_n$. Through $k=10^6$, multipliers up to 1,024 eliminate **2,354 of the 5,919 pairs** left by those two tests. H2 remains open. We also prove a limitation of this method for any fixed multiplier bound.

## A family where the older tests always miss

Take $k=21+30j$ for $j\ge0$. Both earlier candidates are composite because they are multiples of five.

$$
4k+1=5(17+24j),\qquad 12k-7=5(49+72j).
$$

Set $q=8p+1=329+480j$. If $q$ is prime and $t\mapsto t^2-2$ takes some residue to $-6$ after three iterations modulo $q$, then $q$ properly divides $P_p$. Among the **primes $q$ in this progression**, the relative natural density with this property is $1/4$. The written sieve argument below gives infinitely many such cases with no prime dividing either index below a fixed positive power of $k$. Infinitude with both ordinary indices prime remains unknown.

Through $k=10^6$, this progression contains 2,458 pairs with **both ordinary indices prime**. The single test at $8p+1$ eliminates 127 of them. All the tests through multiplier 1,024 together eliminate 977, including those 127. The first row below belongs to this progression. The other two illustrate the broader criterion. All three lie beyond the lab's earlier interval ending at $k=140{,}000$. Lean checks both ordinary primes, both old candidates' compositeness, the new divisor and membership in A267297. [Family and example proofs](MultiplierTests.lean)

| $k$ | $p,s$ | Factor $q$ | Root $t$ of $C_m(t)=-6$ modulo $q$ |
| ---: | --- | --- | ---: |
| 146,631 | 293,261 and 293,263 | $8p+1=2{,}346{,}089$ divides $P_p$ | 390,068 |
| 144,555 | 289,109 and 289,111 | $8p+1=2{,}312{,}873$ divides $P_p$ | 1,008,607 |
| 142,065 | 284,129 and 284,131 | $18s-1=5{,}114{,}357$ divides $P_s$ | 1,819,994 |

For the first row one can check the certificate using just three modular squarings. Subtracting two after each squaring modulo $2{,}346{,}089$ gives

$$
390068\longmapsto 2134705\longmapsto 1930449\longmapsto 2346083\equiv -6.
$$

There is also a power-residue interpretation for this row and the whole $8p+1$ family. Choose $w^2=2$ in $\mathbb F_q$. The criterion below becomes $(1+w)^{(q-1)/4}=-1$ since $p$ is odd. In the cyclic group $\mathbb F_q^\times$ this means $1+w$ is a square but has no fourth root. The other choice of $w$ gives the same test since $1-w=-1/(1+w)$ and $4\mid(q-1)/2$.

## One criterion for both signs

Let $C_0=2$, $C_1=X$ and $C_{j+2}=X C_{j+1}-C_j$. These are the normalized Chebyshev polynomials, also called Dickson polynomials with parameter one. In particular $C_2=X^2-2$ and $C_{ab}=C_a\circ C_b$.

**Theorem.** Let $q$ be prime. Suppose either $q=mn+1\equiv1\pmod8$ or $q=mn-1\equiv5\pmod8$, with $m,n>0$. Then

$$
q\mid P_n \quad\Longleftrightarrow\quad
C_m(t)=-6\ \text{for some }t\in\mathbb F_q.
$$

This holds for composite $n$ and when $m$ and $n$ have a common factor. For the general theory behind this criterion see Wojtkowski on Chebyshev traces and Sanna on the index of appearance of Lucas sequences. We specialize these ideas to the two sides of H2 and give a direct proof in Lean. [Wojtkowski, Theorem 1 and Lemma 8](https://arxiv.org/pdf/2410.22831#page=8) · [Sanna, Lemmas 3.4–3.5](https://arxiv.org/abs/2212.06127) · [Lean proof over the algebraic closure](PellTrace.lean)

**Proof.** In an algebraic closure of $\mathbb F_q$ choose $w^2=2$. Put $\alpha=1+w$, $\beta=1-w$, and $\delta=\alpha/\beta=-3-2w$. Then $\delta+\delta^{-1}=-6$, $\delta\ne\delta^{-1}$, and $2wP_n=\alpha^n-\beta^n$. Thus $q\mid P_n$ exactly when $\delta^n=1$. Write $\epsilon=1$ in the first case and $-1$ in the second. The supplementary law for $2$ gives $w^q=\epsilon w$, hence $\delta^q=\delta^\epsilon$.

Suppose $\delta^n=1$. Choose $y^m=\delta$. Since $y^{mn}=1$ and $q=mn+\epsilon$, we have $y^q=y^\epsilon$. Thus $t=y+y^{-1}$ is fixed by Frobenius and belongs to $\mathbb F_q$. The recurrence gives $C_m(t)=y^m+y^{-m}=-6$.

Conversely, given a root $t$, choose $y$ with $y+y^{-1}=t$. Then $y^m$ is either $\delta$ or $\delta^{-1}$. Replacing $y$ by its inverse if necessary gives $y^m=\delta$. Frobenius permutes $y,y^{-1}$. Raising to the $m$th power forces $y^q=y^\epsilon$ because $\delta\ne\delta^{-1}$. Hence $\delta^n=y^{mn}=1$. This proves both directions.

**Exact range.** At an odd prime index $n$, every prime divisor $q$ of $P_n$ has one of these two shapes by the order argument in our preceding note. For any $B\ge0$, testing $m\le B$ detects a divisor exactly when $P_n$ has a prime divisor at most $Bn+1$. Indeed, for $m>B$ the smaller possibility $mn-1$ is already larger than $Bn+1$ since $n\ge3$. In H2 both indices are at least 13, and $P_n>1024n+1$ there by induction. Every hit through 1,024 therefore proves compositeness. Lean checks the equivalence with the original H2 after all such hits are removed. [Range and reduction proofs](MultiplierTests.lean)

## Coverage through one million

The count starts with odd $7\le k\le10^6$ for which $p,s$ are prime and the Robbins and Sun tests both fail. Each pair is counted once, at its first successful multiplier. The two previous endpoints $8p+1$ and $16s+1$ account for 311 and 112 hits, with one overlap at $k=6855$.

| Largest multiplier | Additional pairs excluded | Pairs left by these tests |
| ---: | ---: | ---: |
| 8 | 311 | 5,608 |
| 16 | 422 | 5,497 |
| 32 | 996 | 4,923 |
| 64 | 1,242 | 4,677 |
| 128 | 1,587 | 4,332 |
| 256 | 1,868 | 4,051 |
| 512 | 2,124 | 3,795 |
| 1,024 | 2,354 | 3,565 |

The enumeration uses modular powering to find factors and constructs a root for every positive certificate. When $am\equiv1\pmod n$, a root is $C_a(-6)$ since $\delta^n=1$. We compute consecutive traces by doubling. Larger moduli pass a base-two Fermat filter before complete trial division of possible hits. Of the 2,354 excluded pairs, 1,888 have $k>140{,}000$. The 3,565 remaining pairs may have larger factors. [Count script](check_multipliers.py)

## Why each admissible multiplier can add infinitely many cases

The following is a written argument using Chebotarev. Fix a side $n=2k+c$ with $c=\pm1$, an even multiplier $m\ge2$, and a sign $\epsilon=\pm1$. Call $q=mn+\epsilon$ admissible if at $k\equiv3\pmod6$ it has the required residue modulo eight and is nonzero modulo three. Both conditions are constant on that progression. In the split case $8\mid m$. In the inert case $m\equiv2\pmod4$.

**Density in a progression.** Fix an admissible form. On any progression $k=k_0+Dj$ with $k_0\equiv3\pmod6$, $D>0$ and $6\mid D$, write $a=m(2k_0+c)+\epsilon$ and $M=2mD$. Assume $\gcd(a,M)=1$. Among primes $q\equiv a\pmod M$ the relative natural density satisfying $q\mid P_n$ is $2/m$.

To prove this, put $d=m/2$, $L=\mathbb Q(\zeta_M)$, $\alpha=1+\sqrt2$, and $y=\alpha^{1/d}>0$. The field $L$ contains $\sqrt2$ and all $m$th roots of unity. The extension $E=L(y)$ is Galois over $\mathbb Q$ since a conjugate of $\alpha$ is either $\alpha$ or $-1/\alpha$, and therefore every conjugate of $y$ lies in $E$.

We have $[E:L]=d$. Indeed the automorphisms over $L$ multiply $y$ by a subgroup of the $d$th roots of unity. If the subgroup has order $h<d$ then $y^h\in L$, forcing $\alpha^{1/\ell}\in L$ for some prime $\ell\mid d/h$. Every real subfield of the abelian extension $L/\mathbb Q$ is totally real. The case $\ell=2$ is impossible because the conjugate $1-\sqrt2$ is negative. For odd $\ell$, the unique real $\ell$th root $x$ of $\alpha$ must be fixed by every automorphism over $\mathbb Q(\sqrt2)$, so $x\in\mathbb Q(\sqrt2)$. It is an algebraic integer of norm $-1$. Then $1<x<1+\sqrt2$ forces its integer trace $x-1/x$ to equal 1. This would put $\sqrt5$ in $\mathbb Q(\sqrt2)$.

There are $d$ lifts to $E$ of the cyclotomic automorphism given by $a$. Since $n$ is odd, $q\mid P_n$ exactly when $\alpha^{2n}=-1$ modulo a prime over $q$. Now $y^{q-\epsilon}=\alpha^{2n}$. Away from the finitely many ramified primes this selects exactly the lift $\sigma(y)=-y^\epsilon$. In the split case $d$ is even, in the inert case $d$ is odd, and in each case this image has the required $d$th power. Distinct $m$th roots of unity remain distinct modulo $q$ since $q\nmid m$.

This lift is central. Every automorphism $g$ sends $y$ to $u y^\eta$ with $u^m=1$ and $\eta=\pm1$. Since $\sigma(u)=u^\epsilon$, both composites send $y$ to $-u^\epsilon y^{\epsilon\eta}$ and agree on $L$. Chebotarev now gives relative density $1/d$ in the chosen progression. [Milne, *Algebraic Number Theory*, Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=149)

**Avoiding any finite set of other tests.** For each other distinct candidate form choose a fresh large prime and prescribe a residue of $k$ where that form vanishes. The forms are pairwise nonproportional and also nonproportional to $2k\pm1$. Excluding the finitely many primes dividing their leading coefficients or relevant determinants ensures that the selected $q$ and both ordinary indices stay nonzero. For each additional trial prime $\ell\ge5$ on the ordinary indices, avoid the at most three forbidden residues for $q,p,s$. The primes two and three are already handled. The Chinese remainder theorem gives a progression as above. All the competing candidates are composite for large $j$, while the selected test succeeds for a relative $2/m$ of the primes $q$ there. Growth makes the divisor proper for large $n$.

Thus any admissible multiplier gives an infinite family escaping any fixed finite collection of competing tests. The density is taken among the auxiliary primes $q$ in the constructed progression. Requiring $p,s$ to be actual twin primes is a stronger condition.

## An infinite family surviving a growing index sieve

For the class $k\equiv21\pmod{30}$ we can strengthen the finite-sieve conclusion. **There is a constant $\eta>0$** such that for all sufficiently large $X$ there are $\gg X/(\log X)^3$ primes $X\le q<2X$ satisfying all three conditions below.

1. $q\equiv329\pmod{480}$, so $k=(q+7)/16$ has both old candidates composite.
2. $q\mid P_p$ for $p=(q-1)/8$.
3. Every prime divisor of $ps=(q-1)(q+15)/64$ is at least $X^\eta$.

In particular, both indices have a bounded number of prime factors, counted with multiplicity. This is a written proof. It does not establish primality of both indices.

**Proof.** The primes in the first two conditions form a single Chebotarev class up to finitely many exceptions by the density proof with $m=8$ and $M=480$. The field $E$ has degree $4\varphi(480)=512$ and is unramified outside $2,3,5$. Indeed the cyclotomic part is unramified outside those primes, and the discriminant of $T^4-\alpha$ over $L$ is a unit times a power of two. Write $N$ for the number of these primes in $[X,2X)$. Thus $N\sim X/(512\log X)$.

Fix $0<\theta<1/256$ and put $Y=X^\theta$. For $d$ coprime to $30$ let $R(d)$ be the largest absolute deviation, over reduced classes modulo $d$, of the count in a class from $N/\varphi(d)$. The Murty–Murty distribution theorem gives $\sum_{d\le Y,\ (d,30)=1}R(d)\ll_A X/(\log X)^A$ for every fixed $A>0$. [Thorner, Lemma 4.1 and equation (4.4)](https://arxiv.org/pdf/1401.6677#page=8)

The indices are $41+60j$ and $43+60j$, so neither is divisible by $2,3,5$. For each prime $\ell\ge7$, their product is divisible by $\ell$ precisely in the two distinct reduced classes $q\equiv1,-15\pmod\ell$. For squarefree $d\le Y$ coprime to $30$, the count with $d\mid ps$ is therefore

$$
N g(d)+r_d,\qquad g(d)=\prod_{\ell\mid d}\frac{2}{\ell-1},\qquad
|r_d|\le 2^{\omega(d)}R(d),
$$

where $\omega(d)$ counts distinct prime factors. Set $g(\ell)=0$ for $\ell=2,3,5$, with zero remainder for moduli divisible by these primes. The trivial bound $R(d)\ll X/\varphi(d)$ and Cauchy–Schwarz give

$$
\left(\sum_{d\le Y}|r_d|\right)^2
\ll \frac{X}{(\log X)^{16}}\,
X\prod_{\ell\le Y}\left(1+\frac{4}{\ell-1}\right)
\ll \frac{X^2}{(\log X)^{12}},
$$

where the sum is over squarefree moduli and the last estimate follows from Mertens' theorem. The sieve has dimension two since $g(\ell)=2/\ell+O(\ell^{-2})$ for $\ell\ge7$. Apply the fundamental lemma with level $Y$ and cutoff $z=Y^{1/u}$ for a sufficiently large fixed $u$. Its lower main term is at least $\tfrac12 N\prod_{\ell<z}(1-g(\ell))\asymp X/(\log X)^3$, which dominates the summed remainders. This gives the claim with $\eta=\theta/u$. [Tao, 254A Notes 4, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## A limit of fixed lists

For every bound $B$ and odd trial modulus $D$, Lean proves that arbitrarily large $k\equiv3\pmod6$ have $D\mid k$ and **every allowed candidate with $1\le m\le B$ composite**, even with either chosen ordinary index prime. Since $2k\pm1\equiv\pm1\pmod D$, both pass the specified finite sieve.

Take an odd multiple $b$ of $3D$ and all odd numbers through $2B+1$. Set $k=b(1+2(4b+1)j)$ with $j>0$. For even $4\le m\le B$ each candidate $m(2k\pm1)\pm1$ is divisible by $m-1$ or $m+1$, and strictly larger. The only admissible $m=2$ case is $4k+1$, divisible by $4b+1$. Either chosen ordinary index runs in a reduced progression modulo $4b(4b+1)$ since $3\mid b$. Dirichlet's theorem supplies arbitrarily large primes in it. [Lean proof of unbounded avoidance](MultiplierTests.lean)

**What if we insist on both indices being prime?** For fixed $B$, the number of twin-index pairs with $k\le X$ caught by these tests is $O_B(X/(\log X)^3)$. Indeed a hit requires $p,s,q$ all to be prime. For each candidate form $q$, omit $2,3$ and the finitely many primes dividing the three leading coefficients or pairwise determinants. The product $psq$ has three roots modulo each remaining prime. For squarefree $d$ supported on those primes the count of $k\le X$ with $d\mid psq$ is $X3^{\omega(d)}/d+O(3^{\omega(d)})$. The same fundamental lemma with dimension three, level $X^{1/2}$ and cutoff $X^{1/(2u)}$ for fixed large $u$ gives the upper bound. The total remainder is $O(X^{1/2}(\log X)^3)$ by an Euler product, and the $k$ with a form below the cutoff contribute $O_B(X^{1/(2u)})$. Sum over the finitely many forms.

Consequently, **if** the number of these twin indices grows on the scale $X/(\log X)^2$, the fraction caught by any fixed list tends to zero. That lower bound for twin indices is conjectural. The observed 39.8% through one million is a finite count.

## Replay

After `./lab setup`, run the following commands at the repository root.

~~~sh
python3 -B problems/oeis-a267297/check_multipliers.py
python3 -B problems/oeis-a267297/check_structure.py --certificates
~~~

The second command replays the general theorems and checks a list of 2,354 distinct indices in Lean. Python supplies integer triples $(k,n,q)$. Lean checks the ordinary primes, failure of both preceding tests, a proper divisor within the new bound, and the original membership predicate for each index. It also verifies that 1,888 entries exceed 140,000 and 977 belong to the progression. For 127 distinct entries in that progression Lean proves directly that $8p+1$ is prime and divides $P_p$.

These are certified lower bounds. The total of 5,919, the exact counts for each cutoff and the 3,565 remaining pairs come from the enumeration. The density and sieve arguments are written proofs. Omitting `--certificates` skips the large finite list. [Kernel checks](MultiplierCertificates.lean) · [Replay script](check_structure.py)
