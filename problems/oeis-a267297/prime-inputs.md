# How much depends on the input of norm 7?

December 19, 2026 · [Fixed-input index bounds](period-counts.md) · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2)

At $k=15$, with indices 29 and 31, the [original input](lift-returns.md) passes at $P_{29}$ and fails at $P_{31}$. Here are two explicit inputs that **pass at both**, even for the strengthened test. Both come from a single prime norm congruent to 7 modulo 8. The full first return times have gcd 1 in one example and 3 in the other.

These are counterexamples to a proposed extension to arbitrary prime norms. They leave the question at norm 7 open. They also show why a density calculation, even one describing actual periods in an input family, does not decide a specified input.

## Two simultaneous passes

Write $\alpha=1+\sqrt2$, $\beta=\alpha^2$ and
$$
w(a,b)=\frac{a+b\sqrt2}{a-b\sqrt2},\qquad p=a^2-2b^2.
$$
For $Q=P_n$, let $G_n$ be the norm-one group modulo $Q$ and $B_n=\langle\beta\rangle$, of order $2n$ for the prime indices used here. The first return $r_n$ is the order in $G_n/B_n$. The [short test](pell-lift.md) requires $r_n\mid e_n$ where $T_n=P_n-(2/n)$ and $e_n=T_n/(2n)$. The [strengthened test](pell-lift.md#the-strengthened-test-and-its-bound) also checks the first nonidentity power along each descent through $T_n/2^j$ and $T_n/n^j$.

| $(a,b)$ | Prime norm $p$ | $r_{29}$ | $r_{31}$ | Gcd | Short | Strengthened |
|---|---:|---:|---:|---:|---|---|
| $(3,1)$ | 7 | 30,731,367 | 34,362,384 | 3 | Fails at 31 | Fails at 31 |
| $(42255,19297)$ | 1,040,736,607 | 256,094,725 | 21 | 1 | Both pass | Both pass |
| $(440267,16261)$ | 193,306,191,047 | 153,656,835 | 21 | 3 | Both pass | Both pass |

Each new period divides its $e_n$ and is coprime to $2n$. It therefore divides **every** integral exponent in both descent chains. For the original input, the local period at $3272609\mid P_{31}$ is $8\cdot3299$, and $3299\nmid e_{31}$.

[ConcreteReturns.lean](ConcreteReturns.lean) verifies the input ratios, exact periods, gcds and membership throughout both chains for the two new rows. The [Python replay](check_period_counts.py) checks the prime norms by trial division and independently verifies the powers. The group counts and theorems below are written proofs.

## Exact fractions at k = 15

$P_{29}$ is prime, so all inputs pass there. The other modulus is
$$
P_{31}=61\cdot1301\cdot3272609.
$$
The three local norm-one groups are cyclic of orders $62,1302,3272608$. Projection identifies $B_{31}$ with the entire first group. Hence every element has a unique representation
$$
\beta^j(1,x,y),\quad j\bmod 62,\quad
x\in C_{1302},\quad y\in C_{3272608}.
$$
The period is the order of $(x,y)$. Since $e_{31}=4188992304$, the two gcds with the last two group orders are 1302 and 496. The short pass fraction for uniform group inputs is therefore
$$
\frac{1302\cdot496}{1302\cdot3272608}=\frac1{6598}.
$$

For $\ell=2,31$, suppose $\ell$ divides the quotient order. Its valuation in the order of the full element is then exactly its valuation in the quotient order, since $\beta^j$ has squarefree order. After a short pass, the first nonidentity power during this descent still has nonidentity projection in the quotient. It fails the strengthened test. Conversely if the quotient order is coprime to 62 and divides $e_{31}$, every descent power belongs to $B_{31}$.

Thus the strengthened test passes exactly when $y=1$ and the order of $x$ divides 21. Its fraction is
$$
\frac{21}{1302\cdot3272608}=\frac1{202901696}.
$$
This decomposition also gives a way to find examples. Prescribe the same $\beta^j$ at 61 and 3272609, and at 1301 multiply it by an element of order 21. For a point $x_0+y_0\sqrt2$ of norm one with $y_0$ invertible, the required parameter $a/b$ is $(1+x_0)/y_0$. Combine the three residues of this parameter by the Chinese remainder theorem and look for integer representatives of prime norm.

## A distribution theorem for one input used across many pairs

Let $p$ vary over rational primes $7\bmod8$. Choose a generator $\pi_p$ of norm $p$ in $\mathbb Z[\sqrt2]$ and use the **same** $w_p=\pi_p/\bar\pi_p$ at every index in a fixed finite list. This includes the original input at $p=7$. Below, density means natural density relative to these rational primes.

**Theorem.** For any finite list of distinct odd prime indices $n\ge5$, the joint law of their actual return times as $p$ varies is that of the orders of independent uniform elements of the quotients $G_n/B_n$. The same conclusion holds jointly for orders and both lift verdicts, using uniform elements of the full groups for the verdicts.

**Proof.** Put $\mathcal O=\mathbb Z[\sqrt2]$ and $M=\prod_n P_n$. The Pell numbers in the product are pairwise coprime, since a common odd prime would have rank dividing two distinct prime indices. Every prime divisor of $M$ is $1\bmod4$ by the Pell norm identity, so $p$ is always coprime to $M$.

The ring is norm Euclidean. Rounding both coefficients gives a remainder ratio of absolute norm at most $1/2$. Since $(2/p)=1$, $p$ splits and has a generator of norm $p$, made totally positive using the units $-1,\alpha$. The [unit group](rank-count.md#joint-distribution-at-2-and-3) consists of $\pm\alpha^j$. Replacing a generator by an associate multiplies its ratio by a power of $-\beta$, which belongs to every $B_n$. Switching prime ideals inverts the ratio up to that same ambiguity.

The order and short verdict depend only on the quotient and are invariant under inversion. The strengthened verdict is also invariant. Along a descent for $\ell=2$ or $n$, every integral exponent except possibly the last is divisible by $2n$. At such steps multiplication by an element of $B_n$ has no effect on the powered element. At the last step membership in $B_n$ is unaffected, with the identity counted as a success.

Use the ray class group of modulus $8M$ and both real places. Because every ideal is narrowly principal, this group is the group of invertible residues modulo $8M$ divided by the image of the totally positive units. Indeed assign an ideal its totally positive generator modulo $8M$, up to these units. Conversely every invertible residue admits a totally positive lift by adding a sufficiently large positive multiple of $8M$.

Prime ideals are uniformly distributed among these classes by the ray class field theorem and Chebotarev. For the class field identification see [Sutherland, Lecture 26, Proposition 26.10 and Corollary 26.11](https://math.mit.edu/classes/18.785/2016fa/LectureNotes26.pdf#page=6). For natural density use the prime-counting form of [Chebotarev in Sanna, Theorem 4.5](https://arxiv.org/pdf/2008.12506#page=3) in this fixed abelian extension. Prime ideals of residue degree greater than one have negligible count. The condition on the norm modulo 8 is constant on each ray class. Conditioning on norm 7 modulo 8 imposes no constraint modulo $M$ by the Chinese remainder theorem before dividing out the units. The two prime ideals above the same rational prime give identical observables by inversion. Thus the distribution for our observables is exactly that obtained from independent uniform units modulo each $P_n$.

Finally the homomorphism $u\mapsto u/\bar u$ from these units onto $G_n$ is surjective. Work modulo one odd prime power at a time. For a norm-one point $x$, take $u=1+x$ if that is a unit. Otherwise $x$ reduces to $-1$ in the residue field, or in both factors in the split case since the two components are reciprocal. Then $u=\sqrt2(1-x)$ is a unit and has ratio $x$. Combine the preimages by CRT. Surjectivity gives the uniform group law claimed.

**Application at 15.** The two fractions above are consequently exact densities among prime norms $7\bmod8$ used at both indices. Given a strengthened simultaneous pass, $r_{31}$ is the order of a uniform element of $C_{21}$, and $r_{29}$ that of an independent uniform element of $C_{768284175}$. Their only possible common prime is 3, to exponent one. Each order contains 3 with probability $2/3$. Thus the conditional fractions of gcd 1 and gcd 3 are $5/9$ and $4/9$ respectively.

## A finite-range reformulation of H2

Let $\mathcal K$ be any finite set of genuine indices $k\ge7$ for which **at least one** of the two Pell numbers is composite. Let $\lambda_k$ be the simultaneous strengthened pass fraction for independent uniform inputs at its two indices. The prime indices for different $k$ in the set are distinct. The theorem therefore gives the following density of prime norms for which one common input detects a failure at every $k\in\mathcal K$.
$$
\prod_{k\in\mathcal K}(1-\lambda_k).
$$

This density is bounded away from zero by an absolute constant independent of the finite set. In fact the [composite-input bound](pell-lift.md#the-strengthened-test-and-its-bound) gives $\lambda_k\le 1/(4k-3)$. The sum of these bounds over all genuine $k$ converges by the elementary twin-prime upper sieve $O(X/(\log X)^2)$ on dyadic intervals, as in [Step 3 with modulus 1](period-counts.md#3-a-single-exceptional-set-for-the-indices). So even the infinite product of the lower bounds is positive.

If **both** Pell numbers are composite at every $k$ under consideration, we can give a simple numerical bound. In that case
$$
\sum_{k\in\mathcal K}\lambda_k\le
\sum_{k\ge9}\frac1{(4k-3)(4k+1)}=\frac1{132}.
$$
At least $131/132$ of the prime norms in the density sense detect a failure at every index in any such finite set.

In particular H2 is equivalent to the following assertion. There is an absolute $c>0$ such that for **each** cutoff $K$, at least a fraction $c$ in the density sense of the prime norms $7\bmod8$ detect a strengthened failure at every genuine $k\le K$. One direction follows from the product bound. Conversely if both Pell numbers were prime at some genuine pair, every input would pass there. The non-genuine indices already follow from the [prime-index reduction](odd-indices.md).

The density limit is taken over the input prime **first**, with $K$ fixed. A lower bound uniform in $K$ for those densities does not supply one rational prime that works for all $K$. In particular it cannot select 7. Within norm 7, changing the generator gives no extra freedom at all.

## Verification

~~~sh
./lab lean problems/oeis-a267297/ConcreteReturns.lean
python3 -B problems/oeis-a267297/check_period_counts.py
~~~
