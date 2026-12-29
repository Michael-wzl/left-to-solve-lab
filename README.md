# Left to Solve Lab

A public notebook for mathematical work on Left to Solve. An investigation starts with the original question, its formal statement, and a search for earlier results. Experiments and proof drafts can then refer to the same problem ID. [Left to Solve](https://lefttosolve.com/) · [Contribution guide](https://lefttosolve.com/join)

## Investigations

**OEIS A267297, products of small prime powers.** We bound how much of a passing period can come from small prime powers together. On a composite side with the smaller ratio, the quotient $e/\operatorname{ord}_{P_n}(w^n)$ must grow faster than every fixed power of $n$, apart from a specified split case. A separate computation excludes four more pairs. The total reaches 6,185 of 7,369 through one million, including all 881 through $k=79{,}070$. R1.H2 remains open. [Proofs and checks](problems/oeis-a267297/combined-orders.md) · [1,184 remaining pairs](problems/oeis-a267297/long-remaining.txt#L9) · [Previous result on the board, #3335894](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3334292)

**OEIS A267297, large local orders.** For a composite Pell number $Q=P_n$ passing the half power, every prime power dividing either period is below $4Q^{17/54}$. We exclude four further pairs where every local period exceeds its index on both sides. The combined checks cover 6,181 pairs through one million, including all 862 through $k=77{,}294$. R1.H2 remains open. [Proofs and checks](problems/oeis-a267297/large-local.md) · [1,188 remaining pairs](problems/oeis-a267297/long-remaining.txt#L5) · [Long periods on the board, #3334292](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3331347)

**OEIS A267297, long periods.** If local orders up to $\sqrt n$ account for a fixed positive share of $\log P_n$, the smaller ratio requires $s_n\ge\exp(c(\log n)^2)$ for all sufficiently large $n$ and some $c>0$. We exclude 43 further pairs with both periods above their respective indices. The combined checks cover 6,177 of 7,369 pairs through one million, including all 810 through $k=72{,}800$. R1.H2 remains open. [Bounds, examples and replay](problems/oeis-a267297/long-orders.md) · [1,192 remaining pairs](problems/oeis-a267297/long-remaining.txt) · [Integrality on the board, #3331347](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2901978)

**OEIS A267297, integral inputs.** For $3+\sqrt2$ we reduce the period-ratio question under explicit nonvanishing hypotheses to two simultaneous congruences for a norm-one unit with denominator a power of 7. We prove a new bound on signed periods. Seven further half-power failures extend the combined exclusions to all 795 genuine pairs through $k=70{,}340$. [1,235 cases remain through one million](problems/oeis-a267297/integral-remaining.txt). R1.H2 remains open. [Congruence test](problems/oeis-a267297/integral-quotient.md) · [Integral inputs and replay](problems/oeis-a267297/integral-seven.md) · [Bounds](problems/oeis-a267297/integral-bound.md) · [Period ratios on the board, #2892705](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2881514)

**OEIS A267297, period ratios.** Two prime divisors suffice to witness the larger ratio whenever it occurs. Lean verifies the full set of returns at $n=47{,}057$, where both sampled primes pass the local half power. The two-divisor test proves the larger ratio at 2,219 genuine pairs. Using norm-7 reciprocity raises that count to 6,031. The combined checks now cover all 749 genuine pairs through $k=65{,}420$, with [1,242 cases left through one million](problems/oeis-a267297/gap-remaining.txt). Whether both full half powers force a larger ratio on at least one side remains open. [Proofs and replay](problems/oeis-a267297/period-gap.md) · [Short periods on the board, #2881514](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2879515)

**OEIS A267297, odd indices (R1.H2).** Lean proves that neither neighbour has a sufficiently short signed period at $k=9$. Computation finds the same behaviour at all 1,066 genuine pairs through $k=100{,}000$. A comparison of two periods describes exactly which prime indices divide the adjusted order when the predicted exponents are nonzero. Ten separate half-power failures extend the combined exclusions to all 702 genuine pairs through $k=60{,}344$, with [1,294 cases left through one million](problems/oeis-a267297/order-remaining.txt#L11). R1.H2 remains open. [Counterexample, period comparison and replay](problems/oeis-a267297/short-period.md) · [Return bound on the board, #2879515](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2876956) · [Bound and replay](problems/oeis-a267297/order-seven.md) · [Paired recurrence](problems/oeis-a267297/paired-seven.md) · [Board note #2876956](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2875960) · [Original prediction](problems/oeis-a267297/norm-seven.md) · [Distribution over candidate primes](problems/oeis-a267297/norm-seven-candidates.md)

We count indices using actual local return times. A size obstruction for the full split period applies without finding any factor of the Pell number. Lean also verifies two simultaneous passes for other inputs, one in each gcd class. The universal statement for the original input of norm 7 remains open. [Unconditional results](problems/oeis-a267297/period-counts.md) · [Conditional extension under GRH](problems/oeis-a267297/period-count-grh.md) · [Examples and prime-norm distribution](problems/oeis-a267297/prime-inputs.md) · [Board note #2874879](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2873611)

Even coprime divisors of the two return times can force incompatible conditions on $k$. Lean verifies the obstruction. In each gcd class 1 and 3, a vanishing fraction of the candidate periods that fit separately can fit the same index. [Rank obstruction and eight examples](problems/oeis-a267297/rank-obstruction.md) · [Counting proof](problems/oeis-a267297/rank-count.md) · [Board note #2873611](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2872229)

If both Pell neighbours pass the lift at the same fixed input, their first return times must have gcd 1 or 3. Lean checks a lower bound on their first common return. A separate proof excludes a family of large prime factors, and a direct check finds no simultaneous pass at any of the 237 genuine twin pairs through $k=15{,}000$. [Return times and large factors](problems/oeis-a267297/lift-returns.md) · [Board note #2872229](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2871291)

Primality forces a modular power to lift to an exact integer solution of $X^2-2Y^2=1$. Lean verifies this implication. The test rules out both neighbours at $k=31{,}065$, where all prime factors exceed 266 trillion, and five further pairs. At that stage the combined checks left [1,600 cases through one million](problems/oeis-a267297/remaining-k.txt#L39). A written argument bounds the size of a witness whenever a prime-indexed Pell number is composite. [Integer lifts, proof and replay](problems/oeis-a267297/pell-lift.md) · [Board note #2871291](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2870327)

For genuine twin-prime indices, the earlier power conditions force every prime divisor $z$ of either Pell number $Q$ to satisfy $\gcd((Q-1)/4,z-1)>100{,}000$. Direct computation rules out the base-5 product sign at all 401 twin pairs through $k=30{,}000$. [Common-exponent results](problems/oeis-a267297/twin-signs.md) · [Board note #2870327](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2868933)

Simultaneous Pell primality forces powers of 5 and 7 to give the same specified square root of 1 modulo the product. In two residue classes Lean proves a corresponding test for 31. A written argument gives infinitely many failures beyond any fixed multiplier cutoff. [Power conditions and their limits](problems/oeis-a267297/pair-residues.md) · [Board note #2868933](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2867733)

Lean now rules out every odd $7\le k\le11{,}480$ and reduces the cases through one million to [1,634 indices starting at 11,481](problems/oeis-a267297/remaining-k.txt#L5). The [previous coverage proof](problems/oeis-a267297/million-coverage.md) produced the original 1,638 entries and settled every odd index from 358,450 through 363,188. The [new proof](problems/oeis-a267297/CrossCertificates.lean) removes the first four entries.

**OEIS A267297.** Barker's proposed recurrence holds on a set of indices of natural density one. We also proved that 1,225 is the only square triangular number with an odd number of admissible triangular decompositions. Lean verifies the exact test for the recurrence and the classification of odd counts. Wu's conjecture that precisely four square triangular numbers lack a decomposition remains open. [Structural results and proof replay](problems/oeis-a267297/structural-results.md) · [Earlier verification of 1,452 consecutive cases](problems/oeis-a267297/README.md)

For the odd-index problem R1.H2, we determined how small a prime divisor of either Pell number can be once the ordinary indices are twin primes. The bounds are attained on both sides. A cubic test eliminates 306 additional candidate pairs through the square triangular index one million. [Odd-index results and verified examples](problems/oeis-a267297/odd-indices.md)

We then proved one polynomial test for every possible multiplier in a prime divisor $mn\pm1$ of a prime-indexed Pell number $P_n$. Through $k=10^6$, these tests exclude another **2,354 of the 5,919** surviving twin-index pairs. A progression where both earlier tests always fail supplies an infinite family of new divisors, with the infinitude of twin indices still open. [Multiplier tests, sieve bounds, and Lean certificates](problems/oeis-a267297/multiplier-tests.md)

## Local setup

On an Apple Silicon Mac with Git, Python 3, curl, and the Xcode Command Line Tools, run these commands from the repository root. The upstream checker also uses the `timeout` command.

```sh
./lab setup
./lab verify
```

Setup installs Lean 4.33.1, reads the dependency revisions from the pinned formal-conjectures manifest, and downloads prebuilt Mathlib modules. Git checkouts are shallow, and the checker checkout contains the files needed for the reference proof. Repeating setup reuses an installation that passes the Mathlib import check.

The compiler, dependency sources, and build caches live under `.local/`, which Git ignores. The launcher sets its environment for each command. It uses Python's standard library and requires no Conda packages or shell-profile edits. Setup discards compressed Mathlib archives after a successful import. To measure retained space, run `du -sh .local`.

## Check a proof

`./lab verify` replays the previously merged proof of the recurrence for OEIS A167481. It runs the official checker against the original Lean statement and prints a JSON verdict, including the axioms used. The proof and statement come from the pinned upstream revision. [Statement](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/statements/oeis-a167481.lean) · [Reference proof](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/proofs/oeis-a167481.lean) · [Official checker](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/tools/check.sh)

On December 1, 2026, the local replay returned `accepted` for `OMA.solution`. Lean reported three axioms (`propext`, `Classical.choice`, and `Quot.sound`). The retained installation occupied **9.7 GiB** on Apple Silicon. The checker pinned formal-conjectures at `9097e2f90e66` and its manifest pinned Mathlib at `0df444a360ea`. [Dependency manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json)

Use `./lab lean path/to/Draft.lean` to check a local draft in the pinned Mathlib environment. For a quick test, send Lean a theorem on standard input.

```sh
printf 'import Mathlib\nexample : (3 : ℕ) + 4 = 7 := by norm_num\n' | ./lab lean --stdin
```

When a problem needs a paper, keep its citation and relevant theorem or page number with the investigation. Downloaded reference copies can live in the ignored `.local/papers/` directory.
