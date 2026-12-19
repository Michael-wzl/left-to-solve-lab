# How much of the Pell exponent must a prime divisor share?

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous signs on the board, #2868933](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2867733) · [Proof of those signs](pair-residues.md)

Assume throughout that $k\ge7$ is odd and **both** $p=2k-1$ and $t=2k+1$ are ordinary primes. These restrictions give $k\equiv3\bmod6$ and $k\equiv0,1,4\bmod5$. Write

$$
\alpha=1+\sqrt2,\qquad \alpha^j=A_j+P_j\sqrt2,\qquad U=P_p,\quad V=P_t.
$$

Take $n=p$ or $t$, put $Q=P_n$, and let $z$ be **any** prime divisor of $Q$. Define

$$
d=(Q-1)/4,\qquad g=\gcd(d,z-1).
$$

**Theorem 1.** If the [necessary power congruences](pair-residues.md) hold, then on **both** sides every such $z$ satisfies

$$
\boxed{g>100{,}000,\qquad 2g\mid z-1.}
$$

There is no upper limit on $k$ in this theorem. The proof reduces a bounded range of $g$ to a finite computation, which also determines the **sharp** first possible $g$ for the two single-side signs alone. It is $42{,}596$.

Two consequences illustrate the scope.

* If $Q\equiv5\bmod8$ and $z=mn+1$, the odd part of $m$ must exceed $100{,}000$. In particular $m\ge800{,}008$.
* If $4k+1$ is prime, the full signs force $k\equiv45\bmod60$ and $k/(3^{v_3(k)}5^{v_5(k)})$ to exceed $100{,}000$. In particular $k>1{,}500{,}000$.

[Theorem 2](#how-often-can-a-small-divisor-pass) gives an upper bound on the number of genuine twin indices where a small divisor of the $5\bmod8$ neighbour can pass even the base-5 product test. [The finite check](#direct-check-on-genuine-twins) shows that this test fails at all 401 twin-index pairs through $k=30{,}000$.

**R1.H2 remains open.** If $Q$ itself is prime then $z=Q$ and $g=d$. The lower bound is easy to satisfy in that case. A proof still has to handle pairs with no small prime divisor at all.

## Which signs are used?

For Theorem 1 we need only these consequences of primality on each side, taken modulo $z$.

$$
\begin{aligned}
  5^d&\equiv(-7)^d\equiv-1,\\
  31^{2d}&\equiv-1 &&(5\nmid k),\\
  P_{61}^d&\equiv-1 &&(61\mid k).
\end{aligned}
$$

The last sign follows from $61\equiv5\bmod8$ and the divisor-index law. This is the only higher Pell base needed for the stated bound. One can replace $P_{61}$ by any representative modulo $z$.

There is a second version using just the **product** tests. With $D=UV$, $a=A_k$, $h=P_k$, $i=(a-h)/2$ and $j=(a+h)/2$, set

$$
E=aij=\frac{a(h^2-1)}4,\qquad R=(-1)^{(k-1)/2}P_{4k}/2.
$$

As proved [previously](pair-residues.md), $U-1=4ai$, $V-1=4aj$, and $E$ is the least common multiple of the two single-side exponents. It is even. The root $R$ equals $(-1)^j$ modulo $U$ and $(-1)^i$ modulo $V$. Define $G=\gcd(2E,z-1)$. If

$$
5^E\equiv7^E\equiv R\pmod z,
$$

then **$G\ge20{,}332$**, again sharp locally. The joint tests modulo $D$ require these congruences at every $z$. A local pass at one divisor need not extend to $D$.

## Reducing infinitely many indices to a finite check

If $x^d=-1$ in $\mathbb F_z$, then $(x^2)^g=1$ by the gcd of the exponents $d$ and $z-1$. Since $g\mid d$, the value $x^g=1$ is impossible. Thus $x^g=-1$ and $(z-1)/g$ is even. In particular

$$
z\mid\gcd(5^g+1,(-7)^g+1),\qquad z\equiv1\pmod{2g}.
$$

For the joint tests, squaring gives $5^G=7^G=1$ in $\mathbb F_z$. Here $4\mid G$ since $E$ is even and $z\equiv1\bmod4$. Therefore

$$
z\mid\gcd(5^G-1,7^G-1),\qquad z\equiv1\pmod G.
$$

For each exponent we can now recover **all** possible prime indices. The [prime-index divisor law](odd-indices.md) gives exactly two shapes

$$
z\equiv1\bmod8,\quad n\mid z-1
\qquad\text{or}\qquad
z\equiv5\bmod8,\quad n\mid z+1.
$$

Indeed $P_n$ is a sum of two coprime squares and the Pell ratio $\alpha/(1-\sqrt2)$ has order $n$ modulo $z$. Frobenius fixes this ratio or inverts it according to $(2/z)$. We call the first case split and the second inert.

Enumerate the prime factors of the appropriate $z\pm1$. There is no ambiguity about the side. For $n\equiv1\bmod4$ we must have $k=(n+1)/2$, and for $n\equiv3\bmod4$ we must have $k=(n-1)/2$. Test the other ordinary prime, $z\mid P_n$, and equality with the actual gcd. For example, computing $P_n\bmod 4(z-1)$ suffices to compute $d\bmod(z-1)$ exactly.

In the range $1\le g\le100{,}000$, **4,473** pairs $(g,z)$ remain after the gcd factorization and the two filters $2g\mid z-1$, $4\mid z-1$. Exactly three have a compatible twin pair and the right gcd. Both single-side signs hold in all three. The remaining displayed residues should be $z-1$.

| $g$ | $k$ | $n$ | $z$ | Test | Actual residue |
| ---: | ---: | ---: | ---: | --- | ---: |
| 42,596 | 231 | 463 | 85,193 | $31^{2d}$ | 1 |
| 47,028 | 1,959 | 3,919 | 94,057 | $31^{2d}$ | 1 |
| 78,322 | 19,581 | 39,161 | 313,289 | $P_{61}^d$ | 90,656 |

This proves Theorem 1 and sharpness for the two single-side signs. For the joint check through $G=20{,}332$ there are **1,821** pairs $(G,z)$ and just two rows with compatible indices and gcd.

| $G$ | $k$ | $n$ | $z$ | $R\bmod z$ | $5^E\bmod z$ | $7^E\bmod z$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 136 | 9 | 17 | 137 | 136 | 136 | 1 |
| 20,332 | 1,695 | 3,389 | 20,333 | 1 | 1 | 1 |

The second row explains why one must keep the stronger single-side congruences. Here $E$ is a multiple of $z-1$, so the desired $+1$ is automatic for every unit. But $g=299$ and $5^d\equiv20194\bmod z$.

## Two consequences for the shape of divisors

**Split divisor on the $5\bmod8$ side.** Here $n\equiv3,5\bmod8$, as is seen from the odd Pell residues $1,5,5,1$ modulo 8. Frobenius gives $\alpha^n\equiv1-\sqrt2\bmod n$ in the quadratic algebra, so $P_n\equiv-1\bmod n$. Hence $n\nmid d$. Write $z-1=2^v b n$ with $b$ odd. Then $g\mid b$ because $d$ is odd. Since $v\ge3$, Theorem 1 gives the first consequence.

**The divisor $z=4k+1$.** If prime it divides $V$ by the [Robbins criterion](odd-indices.md). We have $z\equiv5\bmod8$, so $-1$ is a square but cannot be a fourth power modulo $z$. If $d=(V-1)/4$ is even and $5\nmid k$, the sign for 31 is impossible. If $d$ is even and $5\mid k$, then $5$ is a square modulo $z$ by reciprocity and $5^d$ is a fourth power, again impossible.

Thus $d$ is odd, so $k\equiv1\bmod4$. The sign for 5 forces 5 to be a square modulo $z$, giving $4k+1\equiv\pm1\bmod5$. Of the three allowed classes of $k$ modulo 5, only 0 works. This gives $k\equiv45\bmod60$.

Now $3\nmid d$ since $t\equiv3\bmod8$ gives $P_t\equiv2\bmod3$ by the eight-step recurrence modulo 3. Also $5\mid h$ because $3\mid k$, so $a^2=2h^2-1$ and $2j=a+h$ give $5\nmid aj=d$. Consequently

$$
100{,}000<g=\gcd(d,4k)=\gcd(d,k)
\ \mid\ \frac{k}{3^{v_3(k)}5^{v_5(k)}}.
$$

**A family with no size cutoff.** Still assuming $4k+1$ prime, take $k=15r^e$ with $r$ prime and $e\ge1$. Only $r=7,31$ can remain, with $e$ odd and $r^e>100{,}000$. In particular the signs cannot all hold for **any $k=15r$** in this family.

Indeed $r=2,3,5$ are already excluded. The preceding restriction forces $r\mid d$, and $k\equiv1\bmod4$ forces $r\equiv3\bmod4$ and $e$ odd. Write $\chi=(2/r)$. Frobenius gives

$$
2d=a(a+h)\equiv A_{15}(A_{15}+\chi P_{15})\pmod r.
$$

Here $A_{15}=7\cdot31^2\cdot41$, $A_{15}+P_{15}=P_{16}=16\cdot3\cdot17\cdot577$ and $A_{15}-P_{15}=P_{14}=2\cdot13^2\cdot239$. The only extra candidate $239\equiv7\bmod8$ has $\chi=1$, so the minus sign producing it is unavailable. This proves the claim. All these statements concern **failure of the signs** in a family where a divisor is already known.

## A bound that grows with the divisor

The cutoff in Theorem 1 can be complemented by a bound increasing with $z$. Impose the full [previous signs](pair-residues.md) locally at $z$, including the opposite-neighbour and divisor-index tests. Let $\mathcal B$ be the following set of rational primes and write $r=|\mathcal B|$.

| Class | $\mathcal B$ | $r$ |
| --- | --- | ---: |
| $5\nmid k$ | $2,5,7,31$ | 4 |
| $5\mid k$ | $2,5,7,29,31,41,269$ | 7 |

Then every such $z$ satisfies

$$
\boxed{g>\frac14\left(\frac{\log z}{\sum_{b\in\mathcal B}\log b}\right)^r.}
$$

Moreover for each class and $B\ge2$, the number of genuine twin pairs **of any size** with a locally passing $z$ and $g\le B$ is

$$
\ll \frac{B^{1+1/r}}{\log(2B)}.
$$

In particular, on the $Q\equiv5\bmod8$ side, the same bound holds for pairs with a passing **split** divisor $z=mn+1$ with $m\le B$, since $g\mid m$. For example, through $k\le X$ at most $O(X^{15/16}/\log X)$ pairs can have such a passing divisor with $m\le X^{3/4}$, even combining the two classes.

**Proof.** All elements of $\mathcal B$ satisfy $b^{4d}=1\bmod z$. For 2 use the opposite neighbour $T$, since $T^d=1$ and $T^2=-4\bmod z$. The signs for 5 and $-7$ suffice for 5 and 7. When $5\nmid k$ use the sign for 31. Otherwise $15\mid k$ and the divisor-index tests at 5 and 15 give

$$
29^{2d}=41^{2d}=P_{15}^{2d}=A_{15}^{2d}=1\bmod z.
$$

Now $P_{15}=5^2\cdot29\cdot269$ and $A_{15}=7\cdot31^2\cdot41$, giving the last two bases. The group generated by the bases has size at most $\gcd(4d,z-1)\le4g$, by cyclicity.

Put $J=\lfloor(4g)^{1/r}\rfloor$. There are $(J+1)^r>4g$ products with all exponents between 0 and $J$. They are distinct as integers by unique factorization. Two coincide modulo $z$, so $z$ is strictly smaller than $\prod b^J$. This proves the pointwise bound.

For the count, take instead $J=\lfloor(4B)^{1/r}\rfloor$ and cancel the common factors from each collision. Every possible $z$ divides at least one nonzero integer

$$
\prod_b b^{\max(v_b,0)}-\prod_b b^{\max(-v_b,0)},\qquad
0\ne v\in[-J,J]^r\cap\mathbb Z^r.
$$

There are $O(J^r)$ differences and the logarithm of each absolute value is $O(J)$. Their product therefore has $O(J^{r+1}/\log(2J))$ distinct prime factors, by counting primes $\le J$ trivially and charging each larger one at least $\log J$ for $J\ge2$. Each prime $z$ determines at most one $n$, since the Pell ratio has order exactly $n$. It then determines $k$. This is the elementary small-subgroup argument of Gupta and Murty, used here with the bases forced by the Pell signs. See [Murty and Petersen, Lemma 4.1](https://www.math.fsu.edu/~aluffi/archive/paper444.pdf#page=6).

## How often can a small divisor pass?

The next result is independent of the finite gcd computation. It quantifies the extra restriction imposed by just **one** of the product tests. It applies to actual twin primes, with no assumption on their abundance.

**Theorem 2.** Let $X/2<k\le X$ satisfy the twin hypotheses above and take an integer

$$
2\le M\le\exp(\sqrt{\log X}/100).
$$

Count $k$ for which **some** $P_n$, with $n=p$ or $t$, has a prime divisor $z$ of one of the following forms with $1\le m\le M$.

* $z=mn-1$ on either side.
* $z=mn+1$ on the side $Q\equiv5\bmod8$.

Impose the single local requirement $5^E\equiv R\bmod z$. The count is

$$
\boxed{\ll \frac{X\log(2M)}{(\log X)^4}.}
$$

In particular at the largest stated cutoff the bound is $O(X/(\log X)^{7/2})$. It covers **every** prime divisor through $Mn+1$ on the $5\bmod8$ side. For the other side it leaves out split divisors.

For either of the two original families $z=2t-1$ and $z=6p-1$, if we require $5^d\equiv-1\bmod z$, the count is $O(X\exp(-c_0\sqrt{\log X}))$ for an absolute $c_0>0$. For $2t-1$ the same estimate already holds with just the product test at $z$.

These are absolute upper bounds. A relative proportion among genuine twins would require a lower bound on their number. A small divisor in this range would itself prove compositeness for sufficiently large $X$. The issue here is whether the power conditions detect it.

### Proof

Put $L=\log X$ and $Y=\exp(\sqrt L)$. Let $H=2E$ for the product test or $H=2d$ for the single-side version. Either test implies

$$
\operatorname{ord}_z(5)\mid\gcd(H,z-1).
$$

The primes with order $\le X^{1/4}$ divide the product of $5^j-1$ for $1\le j\le X^{1/4}$. The logarithm of this product is $O(X^{1/2})$, so there are $O(X^{1/2})$ such primes. For fixed side, sign and multiplier each prime determines at most one $k$. The resulting $O(M X^{1/2})$ cases fit the stronger error estimate.

In the split case under consideration $n\nmid H$. Indeed, for $n=p$ the pair $(P_n,P_{n+2})$ modulo $n$ is $(-1,-1)$, and for $n=t$ the pair $(P_n,P_{n-2})$ is $(-1,-5)$. This follows from $\alpha^n\equiv-\alpha^{-1}\bmod n$ by multiplying by $\alpha^{\pm2}$. Thus $n$ divides neither single-side exponent and cannot divide their least common multiple. Since $z-1=mn$, the order divides $m<X^{1/4}$ for large $X$. This settles the split case.

For the inert case write $m=2u$, so $z=2un-1\equiv5\bmod8$ and $u$ is odd. Fix $u$ and a side $n=2k+s$, $s=\pm1$. It remains to deal with $B=\gcd(H,2un-2)>X^{1/4}$.

**Step 1. A large common prime factor.** The integers for which all prime factors of $B$ are $\le Y$ contribute a small error. For each possible value $b$ of $B$ the congruence $2un\equiv2\bmod b$ has at most two solutions modulo $b$ whenever it is soluble. Since $b\ll MX$, this gives $O(MX/b)$ possible $n$. With $\delta=1/\sqrt L$ the total for this $u$ is at most

$$
\ll MX\,X^{-\delta/4}
\prod_{\ell\le Y,\ \ell\ {\rm prime}}(1-\ell^{-1+\delta})^{-1}
\ll MX\exp(-\sqrt L/4+O(\log L)).
$$

For the second bound, $\ell^\delta\le e$ and the logarithm of the product is $O(\sum_{\ell\le Y}1/\ell)=O(\log L)$ over primes. For instance this sum is at most $e\log\zeta(1+\delta)$ by the Euler product and $\zeta(1+\delta)\le1+1/\delta$.

**Step 2. Intermediate primes.** For an odd prime $\ell\mid B$, work in the algebra $\mathbb F_\ell[\sqrt2]$ defined by $x^2=2$, also when the polynomial splits. Write $\rho_\ell$ for the multiplicative order of $\alpha$. With $\chi=(2/\ell)$, Frobenius sends $\alpha$ to $\alpha$ if $\chi=1$ and to $-\alpha^{-1}$ if $\chi=-1$. Thus $\rho_\ell$ divides $2(\ell-\chi)$ and is coprime to $\ell$.

Since $\ell\mid H$, one of the two indices $n'$ has $P_{n'}\equiv1\bmod\ell$. In the single-side case we use $n'=n$. The norm identity gives $A_{n'}=\pm1\bmod\ell$, so $\alpha^{n'}=\alpha^{\pm1}$. Hence

$$
n\equiv\eta\bmod\rho_\ell,\qquad un\equiv1\bmod\ell,\qquad
\eta\in\{-1,1,3s\}.
$$

For the single-side test only $\eta=\pm1$ occurs. By the Chinese remainder theorem each choice contributes $O(X/(\ell\rho_\ell)+1)$ candidates.

In a dyadic interval $T<\ell\le2T$, at most $O(T^{2/3})$ primes can have $\rho_\ell\le T^{1/3}$. Each such prime divides some $P_j$ with $1\le j\le T^{1/3}$, and $\log P_j=O(j)$. Bounding the other primes using $\rho_\ell>T^{1/3}$ gives

$$
\sum_{\ell>Y,\ \ell\ {\rm prime}}\frac1{\ell\rho_\ell}\ll Y^{-1/3}.
$$

Thus the range $Y<\ell\le X^{2/3}$ contributes $O(XY^{-1/3}+X^{2/3})$ for this $u$.

**Step 3. Large primes force a fourth prime.** If $\ell>X^{2/3}$, write $un=1+c\ell$ with $1\le c\ll MX^{1/3}$. In the same algebra,

$$
\alpha^{2u\eta}=\alpha^{2un}=\alpha^{2+2c\ell}=\alpha^{2+2\chi c}.
$$

If $j=2|u\eta-1-\chi c|$ is nonzero, then $\ell\mid P_j$. For each $c,\eta,\chi$ there are $O(MX^{1/3})$ possibilities for $\ell$ by the size of $P_j$, and each fixes $n$. The total is $O(M^2 X^{2/3})$ for this $u$.

After summing the errors so far over $u$ and the two sides, the total is $O(X\exp(-c_0\sqrt L))$ for some absolute $c_0>0$, for example $1/10$ for large $X$. The only remaining case is

$$
c=|u\eta-1|>0,\qquad \ell=\frac{un-1}{c}\ \text{prime},\qquad
\chi=\operatorname{sgn}(u\eta-1).
$$

**Step 4. Counting the exceptional case.** Since $(u,c)=1$ and $c\mid u(n-\eta)$, write $n=\eta+cr$. The following four linear forms in $r$ must be prime

$$
n,\qquad n-2s,\qquad 2un-1,\qquad ur+\chi.
$$

Their roots in the $n$ coordinate are $0,2s,1/(2u),1/u$, all distinct. The last form is $(un-1)/c$. Their leading coefficients and pairwise determinants have no prime factors outside

$$
\Delta_0=2uc\,|4su-1|\,|2su-1|.
$$

For example substituting $n=\eta+cr$ multiplies each determinant in $n$ by $c$, which is canceled for those involving the last form. If a form has a fixed prime divisor, or the tuple is inadmissible, there are no hits for large $X$. Indeed any fixed divisor divides a coefficient of size $O(M^2)$, and a covering prime for four primitive forms is at most 4. All four values here exceed $X^{2/3}$ for large $X$.

Apply the uniform upper-bound sieve for four linear forms, [Ford, *Sieve Methods*, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19), with $1\le r\ll X/c$. Since $\log(X/c)\asymp L$, the bound for this $u,\eta,s$ is

$$
\ll\frac{X}{cL^4}\left(\frac{\Delta_0}{\varphi(\Delta_0)}\right)^4.
$$

To sum it, put $F(v)=v/\varphi(v)$ for $v>0$. For any fixed integer $a>0$,
$\sum_{v\le W}F(v)^a\ll_a W$. Indeed expand over squarefree divisors and bound the count of multiples of $d$ by $W/d$. The Euler factors of the majorant are $1+((1-1/\ell)^{-a}-1)/\ell=1+O_a(\ell^{-2})$. By submultiplicativity of $F$ and Hölder with four factors, the average of $F(\Delta_0)^4$ on $T\le u<2T$ is bounded uniformly. Each of $u,c,|4su-1|,|2su-1|$ takes positive values $O(T)$ with bounded multiplicity, omitting $c=0$. Since $c\gg u$, summing the dyadic bounds gives $O(X\log(2M)/L^4)$.

**Step 5. The original two families.** For $m=2$ on $n=t$ we have $u=1$ and $\eta=-1,1,3$. The only nonzero $c$ is 2. But then $\ell=(t-1)/2=k$ is a multiple of 3 greater than 3. This is impossible even for the product test.

For $m=6$ on $n=p$ use the single-side test, so $u=3$ and $\eta=\pm1$. Since $z\equiv5\bmod8$, $un-1=(z-1)/2$ has exactly one factor of 2. Thus $c=4$ is impossible. We must have $c=2$, $\chi=1$ and $\ell=(3p-1)/2$.

The allowable $p$ modulo 5 are $1,2,4$. In the first class $5\mid z$ and in the second $5\mid\ell$, so only $p\equiv4\bmod5$ remains. Now $z=6p-1\equiv3\bmod5$ and 5 is a nonsquare modulo $z$. The sign $5^d=-1$ forces $d$ even, since $-1$ is a square. It also forces $4\nmid d$, since $-1$ is no fourth power modulo $z$. Thus $v_2(P_p-1)=3$. The identity $P_p-1=2A_kP_{k-1}$ gives $v_2(P_p-1)=v_2(p-1)$, using $P_{2j}=2A_jP_j$ and $A_j$ odd. Hence $p\equiv9\bmod16$ and $\ell\equiv5\bmod8$, contrary to $\chi=1$. Only the error term remains. This completes the proof.

For related work on shifted primes and recurrence gcds see [Jha and Sanna](https://arxiv.org/abs/2204.05161). The proof above uses the two neighbouring Pell exponents and the additional prime forced by the exceptional equality.

## Direct check on genuine twins

The [million-index table](million-coverage.md) supplies one divisor in 5,703 of the 7,369 twin pairs. Of those divisors, 4,574 give $g\le100{,}000$. The following separate calculation tests the product signs directly at the historical divisors. It checks the period of each base before reducing its exponent and does not assume primality of a stored divisor.

| Conditions imposed at the stored divisor | Still passing locally |
| --- | ---: |
| None | 5,703 |
| $5^E=R$ | 124 |
| Also $7^E=R$ | 43 |
| Also $31^{2E}=R$ where applicable | 23 |
| Also both product signs at every index dividing $k$ | 1 |

At the last case, $k=24{,}969$, we have $E\equiv0\bmod99876$, and $R\equiv1\bmod99877$ at the stored divisor of $P_{49939}$. However, on the **other** side,

$$
2{,}297{,}101\mid P_{49937},\qquad
5^E\equiv1{,}610{,}466,\qquad R\equiv2{,}297{,}100\pmod{2{,}297{,}101}.
$$

Thus all 5,703 have an actual failed product test. This table does not remove any new cases from the earlier list by itself.

For $k\le30{,}000$ there are 401 genuine twin pairs. The stored divisor detects failure of **base 5 alone** for 334. For the other 67, including seven where the stored divisor lets 5 pass, the integer computation of $(5^E-(-1)^j)\bmod U$ is nonzero every time. This proves computationally that $5^E\ne R\bmod D$ on the entire range. The [Lean coverage proof](pair-residues.md#what-changes-in-the-finite-proof) still ends at 11,480. Of the 1,634 entries left by that proof through one million, 28 are covered here, leaving 1,606 for this combination of checks. These are cases left by the lab's proofs and computations, independent of other published Pell searches.

## Verification and replay

* [LocalSigns.lean](LocalSigns.lean) proves the general exponent reductions, the two divisibilities used to enumerate $z$ for the side test, and the coprimality step for a split divisor. The finite enumerations and Theorem 2 are outside Lean.
* [sign_powers.c](sign_powers.c) uses GMP to supply the full gcds and to check each nonzero remainder modulo $U$ **before** printing a small fingerprint. [check_twin_signs.py](check_twin_signs.py) enforces the full ranges, factors by trial division with a guard against unproved cofactors, and reconstructs the indices and the signs. Its direct-check digest detects changes in the list or the fingerprints.
* The earlier single-side identities for 5 and $-7$ use [biquadratic reciprocity](pair-residues.md#a-common-quartic-character-on-divisors). The present work tests the congruences themselves.

From the lab root, using the existing Lean environment and GMP with pkg-config installed, run

~~~sh
./lab lean problems/oeis-a267297/LocalSigns.lean
cc -O3 -std=c11 -Wall -Wextra -Werror problems/oeis-a267297/sign_powers.c $(pkg-config --cflags --libs gmp) -o .local/a267297-signs
python3 -B problems/oeis-a267297/check_twin_signs.py --gmp .local/a267297-signs
~~~

The Python command without options runs only the historical divisor checks. The `--reference` option also computes the gcd lists with Python integers in place of GMP. The 67 full powers require the GMP command.
