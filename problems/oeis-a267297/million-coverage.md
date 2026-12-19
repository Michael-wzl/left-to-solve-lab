# Which odd indices still need a proof?

December 15, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Earlier multiplier note on the board](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2664060)

**December 19 update.** The [next proof](pair-residues.md) excludes the first four entries, leaving 1,634. The numbers below and the [board note](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2666527) describe the December 15 result.

Let $P_n$ be the Pell numbers, $p=2k-1$ and $s=2k+1$. R1.H2 asks whether $P_p$ and $P_s$ can both be prime for odd $k\ge7$. We verified that **any such $k$ through one million belongs to a list of 1,638 distinct integers**. The [list](remaining-k.txt) starts at 10,449. A listed index means this proof leaves the pair undecided. It need not be a new open case in the literature.

The Lean theorem `H2_through_10448` rules out simultaneous primality for every odd $7\le k\le10448$. The proof also covers **every odd $k$ from 358,450 through 363,188**. At each of these 2,369 odd indices the square triangular number belongs to A267297. Lean checks the proof of this interval. The overall conjecture remains open. [Coverage proof](MillionCoverage.lean) · [Earlier numerical and formal work](README.md)

## What the search found

Among odd $7\le k\le10^6$, primality of both Pell numbers requires primality of $p,s$. Those ordinary primes force $k\equiv3\pmod6$. We start with 7,369 such pairs. Each row counts only the cases left after the preceding rows.

| Step | Exclusions | Pairs left |
| --- | ---: | ---: |
| Robbins | 1,144 | 6,225 |
| Sun's cubic criterion | 306 | 5,919 |
| [Multiplier tests through 1,024](multiplier-tests.md) | 2,354 | 3,565 |
| Through $2^{20}$ | 1,620 | 1,945 |
| Through $2^{23}$ | 276 | 1,669 |
| Two earlier interval certificates and one targeted search | 3 | 1,666 |
| Fermat witnesses for every remaining $k\le10{,}000$ | 28 | **1,638** |

The first three rows were reported in [note #2664060](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2525888) and [note #2666527](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2664060). The subsequent steps remove 1,927 of the 3,565 pairs left by those tests, or 54.1%. The table describes the order of the computation. The Lean conclusion is an upper bound on possible exceptions and does not rely on exhaustively searching for divisors at any cutoff.

In the progression $k\equiv21\pmod{30}$, both old candidates are multiples of five. Exactly 682 entries of the published list lie there. Of the 2,458 ordinary twin-index pairs in this progression, the exclusions therefore rise from 977 to **1,776**.

The two larger passes search $q=mn+1$ when $q\equiv1\pmod8$ and $q=mn-1$ when $q\equiv5\pmod8$, for $n=p,s$. These are the two possible shapes at an odd prime index. The search skips candidates divisible by small primes, then works modulo each remaining candidate using the coefficients of $(1+\sqrt2)^n$. Only a proper divisor is needed. For instance the targeted search found

$$
193749370998077 = 270165378\cdot717151-1 \quad\mid\quad P_{717151}.
$$

This removes $k=358575$ on the upper side and extends the gap to the preceding listed value $358449$. The earlier certificates at $k=138789,139371$ come from [PellCertificates.lean](PellCertificates.lean). The search output for the two uniform passes contains [1,896 triples](wide-factors.txt), each written as $k,n,q$. The generator checks each division both by a Pell recurrence and by the trace identity $C_n(-6)=2\bmod q$.

## What Lean verifies

* **Coverage.** Write $k=6i+3$. The range $1\le i<166667$ splits into adjacent windows. Each window supplies triples in increasing order of $i$. Lean checks both ordinary indices for each row and verifies that every omitted position in every gap fails at least one of the two primality tests. The end of one window must match the start of the next. For $t<n\le t^2$, testing $\gcd(n,t!)=1$ suffices to decide primality. This keeps trial division within a practical cost in the kernel.
* **Factors.** At each nonzero witness Lean checks the chosen index and computes the Pell coefficient modulo $q$. It proves $2\le q<P_n$ from the supplied bound and Pell growth. A zero indicates a case to retain. The search program is outside the proof.
* **Fermat checks.** At 28 remaining indices below 10,000, put $N=P_{2k-1}$. A prime $N$ must satisfy $2^N\equiv2\pmod N$. Lean computes $N$ exactly with the Pell recurrence and checks the opposite congruence. The exponentiation splits the bits into halves recursively. Starting with accumulator $t$, a block of $b=2^h$ bits of $e$ returns $t^{2^b}2^{e\bmod 2^b}\bmod N$. The two half-blocks compose because the high bits are processed first. This avoids constructing $2^N$.
* **The surviving list.** The kernel checks length, absence of duplicates and equality with the integers in [remaining-k.txt](remaining-k.txt). It checks that every listed index is at least 10,449. The explicit interval at 358,450 uses the same checked coverage.

The theorem `H2_iff_after_million` splits the original H2 into two tasks. For each listed $k$ one must rule out simultaneous Pell primality. Above one million one need only treat ordinary twin indices for which the tests through $2^{32}$ find no factor on either side. That last step is a general implication from Pell growth. No search through $2^{32}$ is claimed.

## Why increasing the multiplier cutoff has limits

Here is a separate written argument. It strengthens the [fixed-list obstruction](multiplier-tests.md) in two respects. The list may grow with $k$, and the second index has at most two prime factors. The argument uses a theorem on Chen primes and an upper-bound sieve.

**Theorem.** For some constants $c,C>0$ and all sufficiently large $X$, at least $CX/(\log X)^2$ integers $X/2\le k\le X$ have all the following properties.

1. $k\equiv21\pmod{30}$. Thus both old candidates $4k+1,12k-7$ are composite.
2. $p=2k-1$ is prime and $s=2k+1$ is prime or a product of two primes, each at least $(2X)^{1/8}$.
3. For **both** $n=p,s$ and **both** signs, every $mn\pm1$ with $1\le m\le c\log X$ is composite.

In particular, with $B=\lfloor c\log X\rfloor$, the lower Pell number $P_p$ has no prime divisor at most $Bp+1$. This follows from the exact range theorem for a prime index. We make no such inference about prime divisors of $P_s$ when $s$ is composite. In that case index divisibility already settles H2 at $k$.

**Proof.** Set $x=2X$ in [Lewulis, Theorem 1.3](https://arxiv.org/pdf/1601.02873#page=1), with $a=41$ and modulus $60$. Both $41$ and $43$ are coprime to $60$. Removing the $O(\sqrt x\log^2 x)$ contribution of higher prime powers from the weighted sum and dividing by $\log x$ gives $\gg X/(\log X)^2$ primes $X\le p\le2X-2$ with $p\equiv41\pmod{60}$ and $p+2$ as in condition 2. This gives the first two conditions for $k=(p+1)/2$.

We bound the number lost to condition 3 uniformly over multipliers. Fix $m\ge1$, a side $n$ and a sign, and put $q=mn\pm1$. If a candidate counted above has $q$ prime, then $psq$ has no prime factor below $z=X^{1/(2u)}$ for a sufficiently large fixed $u>4$. For primes $\ell\ge5$ outside the divisors of $m(2m-1)(2m+1)$, the product has exactly three distinct roots in $k\bmod\ell$. Indeed the two index forms have different roots, the third slope is invertible, and at the first two roots its values are among $\pm1,\pm2m\pm1$.

Ignore all exceptional primes and sieve on the others with level $X^{1/2}$. For squarefree $d$ supported on the sieving primes the count of $k$ in the interval with $d\mid psq$ is
$$
\frac{X}{2}\frac{3^{\omega(d)}}{d}+O(3^{\omega(d)}),
$$
where $\omega(d)$ counts distinct prime factors. The total remainder is $O(\sqrt X(\log X)^3)$ by the Euler product for the sum of $3^{\omega(d)}/d$ over squarefree $d\le\sqrt X$. The dimension-three upper bound from the [fundamental lemma of sieve theory, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) is uniform in $m$ since removing sieving primes only decreases the product of inverse local factors on any subinterval. Mertens' theorem gives an upper bound
$$
\ll \frac{X}{(\log X)^3} F(m)F(2m-1)F(2m+1),\qquad
F(t)=\prod_{\substack{\ell\mid t\\ \ell\ge5\ {\rm prime}}}(1-3/\ell)^{-1}.
$$

The average of the three factors together is bounded independently of the cutoff. In fact
$$
\sum_{t\le Y}F(t)^3
\le Y\prod_{\ell\ge5\ {\rm prime}}\left(1+\frac{(1-3/\ell)^{-3}-1}{\ell}\right)
\ll Y.
$$
Expand over squarefree divisors and use $\lfloor Y/d\rfloor\le Y/d$. The product converges because each factor is $1+O(\ell^{-2})$. Hölder's inequality on $m,2m-1,2m+1$ now bounds the sum of the triple product for $m\le B$ by $O(B)$. Summing over the four choices of side and sign loses at most $O(BX/(\log X)^3)$ cases. Take $B=\lfloor c\log X\rfloor$ with $c$ small enough to leave at least half the lower bound. This proves the theorem.

The same upper bound applies unconditionally to hits on ordinary twin indices. **If** the number of such twin-index pairs in the interval is $\gg X/(\log X)^2$, every cutoff $B=o(\log X)$ catches a vanishing fraction of them. The lower bound for genuine twins remains conjectural. The unconditional result above permits a semiprime upper index.

## Reproduce

Run these commands at the repository root after `./lab setup`.

~~~sh
python3 -B problems/oeis-a267297/check_coverage.py
python3 -B problems/oeis-a267297/check_structure.py --coverage
~~~

The [first script](check_coverage.py) rebuilds the table from the saved divisors, checks them independently and compares the resulting list with the published file. Its `--list` option prints just the indices. The [second script](check_structure.py) includes the preceding Lean proofs and inserts integer data into the proof templates. It checks the theorem axiom reports for unexpected dependencies. The upstream statement still contains a placeholder for the open conjecture.

To repeat the two larger searches and the extra interval search using the [C program](scan_factors.c), run

~~~sh
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/scan_factors.c -o .local/a267297-scan
python3 -B problems/oeis-a267297/check_coverage.py --scan .local/a267297-scan
~~~

The C program uses a single thread and fixed-size blocks. The optional search checks that the proposed divisors agree with the saved table. Only the Lean replay verifies the Fermat witnesses and the implication for every odd index in the range.
