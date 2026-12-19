# A prescribed square root for a pair of Pell primes

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous coverage note on the board](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2666527)

Write $P_n$ for the Pell numbers. The open question is whether $U=P_{2k-1}$ and $V=P_{2k+1}$ can both be prime for odd $k\ge7$. This would force $2k-1$ and $2k+1$ to be ordinary primes and $k\equiv3\pmod6$. The only possible classes modulo 30 are then 9, 15 and 21. [Earlier reduction](odd-indices.md)

**The joint obstruction.** If both Pell numbers are prime, two fixed bases raised to the same exponent must produce **the same specified nontrivial square root of 1** modulo $D=UV$. In two of the three classes a third base must do so too. All the inputs come from $k$. No search for a prime factor is needed.

Define $a=A_k$ and $h=P_k$ by $(1+\sqrt2)^k=A_k+P_k\sqrt2$. Put

$$
E=\frac{a(h^2-1)}4,\qquad R=(-1)^{(k-1)/2}\frac{P_{4k}}2.
$$

Then simultaneous primality implies

$$
\boxed{5^E\equiv7^E\equiv R\pmod D},\qquad
\boxed{31^{2E}\equiv R\pmod D\quad\text{if }k\equiv9,21\pmod{30}}.
$$

It also forces **each neighbour to be an eighth power modulo the other**. For each positive divisor $\ell\mid k$, the square triangular number $(A_\ell P_\ell)^2$ must be an eighth power modulo $D$. These are necessary conditions. They leave R1.H2 open.

| Result | Verification |
| --- | --- |
| Joint test with 31, and a class of divisors that force the lower test to fail | [Lean](Synchronized.lean) |
| If one neighbour is prime, the other is a nonzero fourth power modulo it | [Lean](PairResidues.lean) |
| Tests with 5 and 7, general quartic signs, eighth powers and the infinite family below | Written proofs |
| Four exclusions from the [previous list](million-coverage.md) and the new bound through 11,480 | [Lean](CrossCertificates.lean) and [independent computations](pair_powers.c) |

## Why the same root appears

For odd $k$, the norm gives $a^2-2h^2=-1$. Set $s=a^2+2h^2=A_{2k}$, $w=2ah=P_{2k}$, $i=(a-h)/2$ and $j=(a+h)/2$. Both $a,h$ are odd. The Pell identities give

$$
U=s-w=4ai+1,\qquad V=s+w=4aj+1,\qquad
D=w^2+1,\quad s^2-2w^2=1.
$$

The factors $U,V$ are coprime since any common odd prime would divide $s$ and $w$. Also $j-i=h$ is odd and $\gcd(i,j)=1$ since $i+j=a$. Thus $E=aij$ is the least common multiple of $(U-1)/4$ and $(V-1)/4$.

Now $sw=P_{4k}/2$. The identities

$$
sw+1=U(s+2w),\qquad sw-1=V(2w-s)
$$

show that $sw$ is $-1$ modulo $U$ and $+1$ modulo $V$. As $2i=P_{k-1}$ and $P_{2m}\equiv2m\pmod4$ by the recurrence, $R=(-1)^i sw$. In particular

$$
R\equiv(-1)^j\pmod U,\qquad R\equiv(-1)^i\pmod V.
$$

The signs are opposite and both moduli exceed 2. Whenever a base $b$ satisfies $b^{(Q-1)/4}\equiv-1\bmod Q$ on **both** sides $Q=U,V$, raising the first congruence to $j$ and the second to $i$ gives $b^E\equiv R\bmod D$. The converse need not be used. Raising a congruence to a power can hide a failed test.

**Example.** At $k=9$ the ordinary indices are 17 and 19. Here $a=1393$, $h=985$, $U=1136689$ and $V=6625109$. The required root is $-1$ modulo $U$ and $+1$ modulo $V$. Taking least nonnegative residues gives

$$
D=7530688524101,\qquad E=337880508,\qquad R\bmod D=3119313320689.
$$

But $31^{2E}\bmod D=4343035794675$. This single mismatch rules out simultaneous primality without first factoring either neighbour.

### A proof using quadratic reciprocity alone

For $k\equiv9,21\pmod{30}$ the pair $(U,V)$ modulo 31 is respectively $(12,6)$ or $(6,12)$. Indeed $(A_{30},P_{30})\equiv(1,0)\pmod{31}$, so the Pell residues repeat after 30 steps. Both 6 and 12 are nonsquares modulo 31. If $Q$ is either prime neighbour then $Q\equiv1\pmod4$, and quadratic reciprocity gives

$$
31^{(Q-1)/2}\equiv\left(\frac{31}{Q}\right)
=\left(\frac{Q}{31}\right)=-1\pmod Q.
$$

Take $b=31^2$ above. This proves the joint test. The [Lean theorem `synchronized_31`](Synchronized.lean) writes $2E=2aij$ and $R=(-1)^i sw$. In the remaining class $k\equiv15\pmod{30}$ both neighbours are $1$ modulo 31. The same sign rule would be wrong there.

## The opposite neighbour as a base

Let $Q$ be one prime neighbour and $T$ the other, without assuming $T$ prime. The identity

$$
h^2T=a^2+Q(T-h^2)
$$

follows from $h^2(U+V)-UV=a^2$. Thus $T=(a/h)^2$ in $\mathbb F_Q$. Also $Q\equiv1\bmod a$ and $Q\equiv-1\bmod h$. As $Q,h\equiv1\pmod4$, quadratic reciprocity with Jacobi symbols gives

$$
\left(\frac aQ\right)=\left(\frac Qa\right)=1,\qquad
\left(\frac hQ\right)=\left(\frac Qh\right)=\left(\frac{-1}h\right)=1.
$$

Consequently $T$ is a fourth power and $T^{(Q-1)/4}\equiv1\bmod Q$. [Lean theorem `pell_pair_fourth`](PairResidues.lean)

**Comparison with Fermat.** Even with composite $Q$, $T^2\equiv-4\bmod Q$ since $U^2+V^2=6UV-4$. The fourth power of the tested residue is exactly $2^{Q-1}\bmod Q$. The fourth-power test requires a particular fourth root of 1. Every base-2 Fermat failure is therefore detected. We have no Pell example separating the two tests on a base-2 pseudoprime. Testing the two neighbours separately is cheaper than powering modulo their product.

## A common quartic character on divisors

This section uses the classical [biquadratic reciprocity law in Sun, §1, equation (1.3)](https://www.impan.pl/shop/en/publication/transaction/download/product/83324#page=1). We use $\mathrm i$ for the Gaussian unit. Let $Q$ be either prime neighbour and $d_Q=(Q-1)/4$. For any positive divisor $c$ of $a$ write $c^*=(-1)^{(c-1)/2}c$. Then

$$
\begin{aligned}
b^{d_Q}&\equiv(-1)^{(b^2-1)/8} &&\pmod Q &&(b\mid h,\ b>0),\\
(c^*)^{d_Q}&\equiv(-1)^{(c^2-1)/16} &&\pmod Q &&(c\mid a).
\end{aligned}
$$

**Proof.** Take the primary Gaussian prime $\pi=\pm(h+\mathrm i(a\pm h))$ of norm $Q$, with the inner sign chosen for the side in question. Its real part is odd and its imaginary part even, so one overall sign makes their sum $1\bmod4$. For an odd rational prime $r\mid ah$, put $r^*=(-1)^{(r-1)/2}r$. We have $r\nmid Q$ and $r^*$ is primary. The reciprocity sign is $+1$ because $r^*\equiv1\bmod4$. Thus

$$
\left(\frac{r^*}{\pi}\right)_4=\left(\frac{\pi}{r^*}\right)_4.
$$

The left symbol reduces to $(r^*)^{d_Q}$ modulo $\pi$. In each case the right symbol is a rational sign, so the resulting congruence holds modulo $Q$.

* If $r\mid h$, then $a^2\equiv-1\bmod r$ and $r\equiv1\bmod4$. In the two residue fields above $r$, the images of $\mathrm i$ are opposite. Hence the images of $\pi=\pm\mathrm i a\bmod r$ are $1$ and $-1$ in some order. The product of the two symbols is $(-1)^{(r-1)/4}=(-1)^{(r^2-1)/8}$.
* If $r\mid a$, then $2h^2\equiv1\bmod r$, so $r\equiv\pm1\bmod8$. Now $\pi^2\equiv\pm\mathrm i\bmod r$. For $r\equiv7\bmod8$ the prime is inert. Its symbol is $(\pm\mathrm i)^{(r^2-1)/8}=(-1)^{(r^2-1)/16}$. For $r\equiv1\bmod8$ the prime splits. At each Gaussian prime above it the symbol is the same Gaussian unit $(\pm\mathrm i)^{(r-1)/8}$. Their product is $(-1)^{(r-1)/8}=(-1)^{(r^2-1)/16}$.

Multiplication gives the formulas, including prime powers. For either denominator $m=8,16$ the sign is multiplicative on integers whose squares are $1\bmod m$, by expanding $(xy)^2-1$. All prime factors of $h$ are $1\bmod4$, so there is no sign adjustment on $b$.

**Fixed bases.** When $3\mid k$ and $k$ is odd, $P_3=5\mid h$ and $A_3=7\mid a$. Both exponents $(5^2-1)/8$ and $(7^2-1)/16$ are 3. Hence $5^{d_Q}\equiv(-7)^{d_Q}\equiv-1\bmod Q$. Since $E$ is even, this proves the two claimed congruences for 5 and 7.

The sign of 7 matters before passing to $E$. For example, at the prime $Q=P_5=29$ from $k=3$, the single-side exponent is 7. We get $(-7)^7\equiv-1$ while $7^7\equiv1\bmod29$.

There is a short check of both signs using [Dirichlet's criterion, Sun, Theorem 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83324#page=2). Write $Q=h^2+y^2$ with $y=a\pm h$ even. For $r=5,7$, the number $r^*$ is a square modulo $Q$ by quadratic reciprocity. It is a fourth power precisely when some $m^2\equiv Q\bmod r$ makes $m(m+y)$ a nonzero square modulo $r$. For $r=5$ we have $m,y\equiv\pm2$ and the possible products are 0 and 3. For $r=7$ we have $m\equiv\pm1$, $y\equiv\pm2$ and the products are 3 and 6. Neither test admits a nonzero square.

**Eighth powers.** The exponents $(a^2-1)/16$ and $(h^2-1)/8$ coincide. If $Q\equiv1\bmod8$, then $d_Q$ is even and $(a/h)^{d_Q}=1$. It follows that $T^{(Q-1)/8}=1$. If $Q\equiv5\bmod8$, fourth powers already form a group of odd order, so every fourth power is an eighth power. This proves the assertion for $T$ by cyclicity of the multiplicative group.

For any $\ell\mid k$ we have $P_\ell\mid P_k$ and $A_\ell\mid A_k$, by factoring the difference and sum of the two conjugate powers with odd exponent $k/\ell$. Apply the formulas with $b=P_\ell$ and $c=A_\ell$. Again the exponents coincide. Thus $c^* b$ is a fourth power modulo either prime neighbour. Its square $(A_\ell P_\ell)^2$ is an eighth power modulo each, hence also modulo their product by the Chinese remainder theorem.

**A test at every divisor of the index.** The odd-index residues $P_1,P_3,P_5,P_7$ modulo 8 are $1,5,5,1$ and repeat since $(A_8,P_8)\equiv(1,0)\pmod8$. The preceding common sign is negative exactly for $\ell\equiv3,5\bmod8$. Raising to the joint exponent removes the sign on $c^*$. Thus

$$
P_\ell^E\equiv A_\ell^E\equiv
\begin{cases}
R & \ell\equiv3,5\pmod8,\\
1 & \ell\equiv1,7\pmod8
\end{cases}
\pmod D.
$$

**An order obstruction.** Exactly one neighbour is $5\bmod8$ and the other is $1\bmod8$, since $i,j$ have opposite parity. The multiplicative order of 7 must be odd on the first and divisible by 4 on the second. In fact, when $Q\equiv5\bmod8$, $d_Q$ is odd so $(-7)^{d_Q}=-1$ gives $7^{d_Q}=1$. On the other side $d_Q$ is even and $7^{d_Q}=-1$. There the order divides $2d_Q$ but does not divide $d_Q$, so its 2-adic valuation is exactly $v_2(Q-1)-1$.

## Failures beyond every fixed multiplier cutoff

A power test can be evaluated without knowing a divisor. To prove that it fails infinitely often outside a given sieve, we construct a divisor beyond the cutoff and show that the necessary sign is impossible modulo that divisor.

**Theorem.** Fix a positive integer $M$ and any finite set $\mathcal S$ of trial primes. There are infinitely many $k\equiv81\pmod{120}$ with all of the following properties. Write $p=2k-1$ and $t=p+2$.

1. Neither $p$ nor $t$ is divisible by a member of $\mathcal S$.
2. Every integer $mn\pm1$ for $1\le m\le M$ and $n=p,t$ is composite.
3. All three product tests fail. None of $5^E,7^E,31^{2E}$ equals $R$ modulo $D$.

This is an unconditional separation from **bounded multiplier tests and finite index trial division**. The proof does not show that both ordinary indices are prime infinitely often. In particular, a composite ordinary index can already settle an instance of R1.H2. Nor does condition 2 exclude all small Pell divisors when an index is composite.

**Why a divisor forces failure.** Here $p\equiv1\bmod16$. Reducing $(1+\sqrt2)^{16}$ modulo 16 gives 1, so $U\equiv1\bmod16$. Thus $i$ is divisible by 4, $j$ is odd, $4\mid E$ and $R\equiv-1\bmod U$. If a prime $z\equiv5\bmod8$ divides $U$, no fourth power equals $-1$ modulo $z$. Indeed $(z-1)/4$ is odd. This contradicts each proposed product congruence. [Lean lemmas `no_negative_fourth` and `lower_31_fails`](Synchronized.lean) give the local obstruction and the failure of the lower test for 31, which already works with $8\mid U-1$.

**Building the progression.** Choose a prime $r\equiv11\bmod60$ greater than $M$ and every member of $\mathcal S$, by Dirichlet's theorem. We will use $z=2rp-1$. Start with $p\equiv161\bmod240$, which avoids 2, 3 and 5 in all of $p,p+2,z$. For each other prime in $\mathcal S$ avoid the at most three classes making one of these forms zero.

For each form $m(p+b)+\epsilon$, where $b=0,2$ and $\epsilon=\pm1$, choose a fresh prime $l$ greater than $(4r+1)M+2r+5$ and all trial primes. Require $p\equiv-b-\epsilon/m\bmod l$. Neither $p$ nor $p+2$ vanishes there, since $0,\pm2m$ cannot equal $\epsilon$. Nor can $z$ vanish, since $m(2rb+1)+2r\epsilon$ is nonzero and smaller than $l$ in absolute value. The Chinese remainder theorem now gives $p\equiv c\bmod L$ making all these forms composite for sufficiently large $p$, with

$$
\gcd(c(c+2)(2rc-1),L)=1.
$$

It remains to get infinitely many primes $z\equiv2rc-1\bmod N$, where $N=2rL$, dividing $P_p$ for $p=(z+1)/(2r)$.

**The exact relative density is $1/r$ among primes in this progression.** Put $\alpha=1+\sqrt2$, $F=\mathbb Q(\zeta_N)$ and $K=F(\beta)$ with $\beta=\alpha^{1/r}>0$. The field $F$ contains $\sqrt2$ and $\zeta_r$. It cannot contain $\beta$. Otherwise complex conjugation, central in the cyclotomic Galois group, makes every conjugate of $\beta$ real. Over $\mathbb Q(\sqrt2)$ there is only one real root of $X^r-\alpha$, so $\beta$ would belong to $\mathbb Q(\sqrt2)$. It would be an algebraic integer of norm $-1$ with $1<\beta<1+\sqrt2$. Its trace $\beta-1/\beta$ would then be an integer strictly between 0 and 2. Trace 1 gives the polynomial $X^2-X-1$, whose roots are not in $\mathbb Q(\sqrt2)$.

The roots of $X^r-\alpha$ are $\zeta_r^b\beta$, and those for the conjugate of $\alpha$ are $-\zeta_r^b/\beta$. Hence $K/\mathbb Q$ is Galois and $[K:F]=r$, since its nontrivial Galois group over $F$ embeds in the group of $r$th roots of unity. On $F$ the automorphism given by exponent $2rc-1$ negates $\sqrt2$ and inverts $\zeta_r$, since this exponent is $5\bmod8$ and $-1\bmod r$. Exactly one lift $\sigma$ sends $\beta$ to $-1/\beta$. It is central. On $F$ all restrictions commute, and on $\beta$ commutation follows directly for both possible images $\zeta_r^b\beta$ and $-\zeta_r^b/\beta$.

At an unramified prime $z$ in the progression choose a Frobenius lift with image $-\zeta_r^b/\beta$ on $\beta$. Modulo the chosen prime of $K$ above $z$,

$$
(-\alpha^2)^p=-\beta^{z+1}\equiv\zeta_r^b.
$$

Since $-\alpha^2=\alpha/(1-\sqrt2)$, the left side is 1 precisely when $z\mid P_p$. The roots of unity remain distinct because $z\ne r$. This picks out exactly the central lift $\sigma$. By [Chebotarev's density theorem, Milne, Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=149), the singleton has prime density $1/(r\varphi(N))$, while the progression has density $1/\varphi(N)$. This proves the relative density and the theorem. The use of a Kummer extension to detect a Lucas divisor is classical. Compare [Sanna, Lemmas 3.4–3.5](https://arxiv.org/pdf/2212.06127#page=4).

**A genuine twin-index example.** Take $r=11$, $k=441$. Both 881 and 883 are prime. The prime $z=19381=22\cdot881-1$ divides $P_{881}$ and is $5\bmod8$. No prime of either *allowed* shape $mn+1\equiv1\bmod8$ or $mn-1\equiv5\bmod8$ occurs on either side for $m\le21$. This illustrates failure beyond the admissible multiplier tests. It was already within the earlier search through 1,024.

As a finite check, take only $k\equiv81\bmod120$ through one million, without imposing the extra congruences to eliminate earlier multipliers. The [replay](check_pair_residues.py) checks the three failed signs modulo $z$ at every divisibility hit. These examples overlap earlier searches.

| $r$ | Prime $z=2rp-1$ | Of these, $z\mid U$ | Of those hits, $p,p+2$ both prime |
| ---: | ---: | ---: | ---: |
| 11 | 2,107 | 183 | 11 |
| 71 | 1,758 | 26 | 1 |
| 131 | 1,701 | 11 | 3 |

## What changes in the finite proof

The first four entries in the [December 15 list](remaining-k.txt) fail the fourth-power test. For each row, reduce $V^{(U-1)/4}$ modulo $U$ first. The table displays that residue and the joint-test values after a final reduction modulo $1{,}000{,}000{,}007$ for readability. Joint-test values are first reduced modulo $D$.

| $k$ | Lower fourth-power test | Required $R$ | $5^E$ | $7^E$ | $31^{2E}$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10449 | 64127995 | 720373799 | 434262482 | 323227870 | 900963241 |
| 10491 | 522625888 | 743245399 | 43451775 | 698290469 | 537735263 |
| 10659 | 216909146 | 619688792 | 926077736 | 208575938 | 6032680 |
| 10689 | 78401830 | 52197391 | 462652202 | 585134888 | 648826133 |

Lean checks the full lower test in each case. The remaining list is exactly the [suffix beginning at 11,481](remaining-k.txt#L5), with **1,634 entries**. Of these, 1,166 are in the classes for 31. This is a count of eligible inputs, with no claim that the tests were run on all of them. The [independent GMP replay](pair_powers.c) compares full residues and verifies that both sides of all four examples also fail base-2 Fermat. These examples improve the formal bound in this lab. They are within earlier numerical searches for Pell primes.

## Reproduce

From the lab root with the [pinned Lean environment](../../README.md) already set up, run

~~~sh
python3 -B problems/oeis-a267297/check_pair_residues.py
python3 -B problems/oeis-a267297/check_structure.py --coverage
~~~

Run `python3 -B problems/oeis-a267297/check_pair_residues.py --list` to print just the 1,634 current indices, one per line. The older `check_coverage.py --list` still reproduces the list of 1,638 from the public note.

The [small checks](check_pair_residues.py) include the example at 441 and individual prime-side controls drawn from [MathWorld's Pell-prime index list](https://mathworld.wolfram.com/PellPrime.html). They do not assume a positive example of simultaneous primality. Omitting `--coverage` checks the general Lean results without the large tables. In the full replay `after_cross_size`, `H2_after_cross` and `H2_through_11480` use the exact old list and the four new exclusions.

For the optional independent computation with GMP and pkg-config installed, run

~~~sh
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/pair_powers.c $(pkg-config --cflags --libs gmp) -o .local/a267297-powers
.local/a267297-powers
~~~
