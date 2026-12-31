# A267297 · Decomposing square triangular numbers

**December 31, two parts of a Pell period.** The same power preserves both ratios and isolates the part of each passing period that determines the ratio. At 1301 this part exceeds $10^{53}$ and the full signed period exceeds $4\cdot10^{105}$. We restrict which primes can occur on the other side if four of these period divisors recur. For composite Pell numbers we also bound each component at every prime divisor. Seven ratio witnesses and three full half-power failures extend the combined checks to 6,211 of 7,369 pairs through one million, including all 975 through $k=90{,}374$. The [1,158 remaining pairs](blocks-remaining.txt) start at 90,375. The simultaneous assertion remains open. [Proofs and replay](twin-blocks.md) · [Proper divisor bound](component-bound.md)

**December 31, returns on large divisors.** Outside a power-saving exceptional count we reach signed periods up to $n^{4/3-\eta}$ for fixed $0<\eta<1/3$. A second test uses local orders on part of one side even when both periods are arbitrarily long. At $k=651$ both periods exceed 32 million, with one full half-power pass and one failure. On the 314 previously unresolved sides checked through $k=200{,}000$, a half-power pass would force a prime above 32 million in every local order. Seven further exclusions give 6,201 of 7,369 through one million, including all 954 through $k=87{,}968$. The [1,168 remaining pairs](determinant-remaining.txt) start at 87,969. The general implication remains open. [Application, limitations and replay](long-ratio.md) · [Determinant proof](return-determinant.md)

**December 29, the missing factor in a period.** Under the half power, when $3\nmid e/T$ and $r=s$, a period close to the earlier lower bound forces the prime powers contributing no 3 to $T$ to have product close to $Q^{1/3}$ on a logarithmic scale. If $3\mid e/T$ then every representation $X^2+6Y^2=Q^2$ has $21\mid Y$. A separate bound uses the 2-part of the order. Nine further exclusions give 6,194 of 7,369 pairs through one million, including all 942 through $k=86{,}870$. The [1,175 remaining cases](long-remaining.txt#L18) start at 86,871. The general implication remains open. [Bounds and replay](missing-factor.md) · [Cubic test](missing-cubic.md) · [Combined orders on the board, #3336885](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3335894)

**December 29, products of small prime powers.** We bound their total contribution to passing periods and give an upper bound on the whole period for composite Pell numbers, with an explicit exceptional equality. At every one of the 340 previously unresolved sides through $k=200{,}000$, a half-power pass would force every local order of $w^n$ to contain a prime above two million. Four full half-power failures extend the count to 6,185 of 7,369 through one million, including all 881 through $k=79{,}070$. The [1,184 remaining pairs](long-remaining.txt#L9) start at 79,071. The general implication remains open. [Proofs and replay](combined-orders.md) · [Prime powers on the board, #3335894](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3334292)

**December 29, large local orders.** A bound on proper divisors limits every prime power in a passing period on a composite side to $4P_n^{17/54}$. This gives a reduced-exponent test for the ratio. At $k=75$ Lean checks that all local periods exceed their indices and proves the full return identity at 151. Four new half-power failures give 6,181 exclusions through one million, including all 862 pairs through $k=77{,}294$. The [1,188 remaining cases](long-remaining.txt#L5) start at 77,295. The general implication remains open. [Proofs and replay](large-local.md) · [Long periods on the board, #3334292](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=3331347)

**December 29, long periods.** We bound the product of prime powers with short local orders even when their lcm is long. At $k=493{,}359$ Lean checks two local half powers and proves $2{,}684{,}762\mid s_{986719}$. It also proves that all full return times are exactly $986719$ times the signed return times, giving the larger ratio. We exclude 43 more pairs with both $s_n>n$, including 41 with a larger ratio. This brings the combined coverage to 6,177 pairs, including all 810 through $k=72{,}800$. The [1,192 remaining cases](long-remaining.txt) through one million start at 72,801. The universal implication remains open. [Product bound and period growth](long-orders.md) · [Verification and replay](long-orders.md#verification-and-replay) · [Integrality on the board, #3331347](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2901978)

**December 19, integral inputs.** Every integral element of norm 7 gives the same periods. With denominators supported at 7, we determine the exact cost of making both ratios small while passing both half powers. A quotient identity gives an equivalent congruence test under explicit nonvanishing hypotheses. Among the [1,235 remaining pairs](integral-remaining.txt), a period bound leaves 463 with at least one side requiring $s_n>2n/3$ if both half powers pass with both ratios small. Seven separate full-power failures extend the combined exclusions to 6,134 pairs through one million, including all 795 through $k=70{,}340$. The general implication remains open. [Congruence test](integral-quotient.md) · [Denominators and replay](integral-seven.md) · [Bounds](integral-bound.md) · [Period ratios on the board, #2892705](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2881514)

**December 19, period ratios.** The ratio $r_n/s_n$ is $n$ exactly when two prime divisors disagree on the $n$-part of the local order or on a specified power of the Pell unit. Lean verifies the full set of return times at $n=47{,}057$. The two-prime test succeeds at 2,219 pairs. A signed character sum forces a third distinct disagreement at 2,421 indices. Using reciprocity, we obtain the larger ratio on one or both sides at 6,031 pairs. The combined checks exclude 6,127 pairs through one million, including all 749 through $k=65{,}420$. The [1,242 unclassified pairs](gap-remaining.txt) start at 65,421. The conditional assertion and R1.H2 remain open. [Proofs and replay](period-gap.md) · [Short periods on the board, #2881514](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2879515)

**December 19, signed periods.** The first genuine pair $17,19$ disproves the universal short-period claim. Lean verifies the exact periods of 244 and 4,712 against cutoffs of 14 and 15. Neither side meets the cutoff at any of the 1,066 genuine pairs through $k=100{,}000$ by computation. We derive an exact period comparison and extend the sufficient condition for a short period to any number of prime factors. Both half powers fail at the counterexample. The conditional question and R1.H2 remain open. Ten further full half-power failures raise the combined count to 6,075 exclusions, including all 702 genuine pairs through $k=60{,}344$. The [1,294 unclassified pairs](order-remaining.txt#L11) start at 60,345. [Proofs and replay](short-period.md) · [Return bound on the board, #2879515](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2876956)

**December 19, adjusted order.** A finite calculation proves $7^a>10^6P_n$ for every positive return time at either genuine index $n$. We deduce a condition forcing $n$ into the adjusted order for every choice of the exponent of $w$. Under the half-power conditions it applies to a family of products of two primes with no size cutoff on the factors. The general implication is open. An index divides the order directly at 5,987 pairs. The combined checks exclude 6,065 pairs through one million, including all 641 through $k=54{,}830$. The [1,304 unclassified pairs](order-remaining.txt) start at 54,831. [Proofs, Lean scope and checks](order-seven.md) · [Recurrence on the board, #2876956](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2875960)

**December 19, simultaneous norm-7 predictions.** One recurrence tests whether a power of the fixed input reaches the Pell ratio on both sides. We determine the exact intersection of the cyclic groups and show why synchronizing the two return times gives no contradiction once both half powers pass. At 5,717 genuine pairs the product of the neighbours divides no term of the recurrence. With 21 further full-power calculations, coverage by the fixed input reaches 5,802 pairs through one million, including all 606 through $k=50{,}750$. The [1,567 unclassified pairs](remaining-k.txt#L72) start at 50,751. The universal exclusion is open. [Theorems, checks and replay](paired-seven.md) · [Previous prediction on the board, #2875960](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2874879)

**December 19, the norm-7 input.** A higher reciprocity calculation predicts the exact Pell unit at a passing exponent, with a possible extra identity when $n$ divides the exponent. It constrains every earlier return, too. Using this input alone we rule out simultaneous short lifts at 5,781 genuine pairs through one million, including all 523 through $k=42{,}428$. Twelve pairs are new to the lab coverage. At seven of them neither Pell number has a prime factor below $3.23\times10^{14}$. The [1,588 remaining cases](remaining-k.txt#L51) start at 42,429. The general question is open. [Proof, Lean scope and replay](norm-seven.md) · [Candidate primes of unrestricted size](norm-seven-candidates.md) · [Board note #2874879](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2873611)

**December 19, actual returns.** We bound the possible full periods at a given index and count genuine indices subject to conditions on the actual local periods. Lean proves that $v^3<8P_n$ for every prime power $v$ dividing a passing split period. The conditional count under GRH covers every local period at prime factors through $X^{4/3-\eta}$ for $X/2<k\le X$. The fixed input of norm 7 remains unresolved. At $k=15$ two different prime-norm inputs give simultaneous passes with gcd 1 and 3 even for the stronger test. No change to the [1,600 remaining cases](remaining-k.txt#L39). [Proofs and checks](period-counts.md) · [GRH argument](period-count-grh.md) · [Other inputs and exact densities](prime-inputs.md) · [Rank note #2873611](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2872229)

**December 19, ranks of period divisors.** Lean checks how different prime factors of the two return times can force the same odd divisor into two of $k-1,k,k+1$. The obstruction catches the full gcd-3 example at $k=15$. Eight pairs through one million have local periods that fit each side separately but conflict together. Seven of the local gcds are 1 and one is 3. The counting result is for candidate periods. The full lift question and the [1,600 remaining cases](remaining-k.txt#L39) are unchanged. [Proof and replay](rank-obstruction.md) · [Counting argument](rank-count.md) · [Previous return-time note #2872229](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2871291)

**December 19, return times.** If both neighbours pass the short lift at $(11+6\sqrt2)/7$, their first return times have gcd 1 or 3. Lean proves that the first common return then exceeds $(2k-1)(2k+1)/48$. A written argument gives a constraint at every prime factor, even when both factors of a semiprime are large. The same fixed input rules out all 237 genuine pairs through $k=15{,}000$ computationally. The universal statement remains open. [Proofs and replay](lift-returns.md) · [Integer lift posted as note #2871291](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2870327)

**December 19, integer lifts.** Primality forces a point modulo $P_n$ to satisfy an exact integer Pell equation after powering. Lean proves the implication. A written argument shows how to find a witness among inputs built from auxiliary primes that cannot divide $P_n$, provided $P_n$ is composite and $n$ is a sufficiently large prime. Six more computational exclusions leave [1,600 cases starting at 37,191](remaining-k.txt#L39). Four of these exclusions have no prime divisor on either side through multiplier $2^{32}$. [Proof and replay](pell-lift.md) · [Previous common-exponent result on the board](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2868933)

**December 19, follow-up.** The previous signs force $\gcd((Q-1)/4,z-1)>100{,}000$ for every prime divisor $z$ of either Pell number $Q$ at genuine twin indices. Lean checks the exponent reductions. A finite calculation supplies the cutoff and a written proof bounds how often a small divisor can pass. The base-5 product test fails throughout $k\le30{,}000$ by direct computation. This leaves [1,606 cases through one million](remaining-k.txt#L33) after combining the formal and computational checks. [Proofs and replay](twin-signs.md) · [Previous structural result posted as note #2868933](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2867733)

**December 19.** A pair of Pell primes forces the same prescribed remainder for powers of 5 and 7 modulo their product. Lean checks a related test with 31 in two residue classes and a fourth-power condition on the neighbours. Four exclusions extend the formal bound to 11,480, leaving [1,634 indices through one million](remaining-k.txt#L5). [Structural obstruction, proof status and replay](pair-residues.md) · [December 15 coverage result posted as note #2867733](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2666527)

**December 15, follow-up.** Lean checks the coverage of all odd $7\le k\le10^6$ and reduces the remaining work in that range to [1,638 explicit indices](remaining-k.txt). It proves R1.H2 through 10,448 and on the odd indices in $358450\le k\le363188$. The full conjecture remains open. [Proofs, search data and replay](million-coverage.md) · [Earlier multiplier result on the board](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2664060)

**December 15.** On $k\equiv21\pmod{30}$ both old R1.H2 candidates are multiples of five. A single new test at $8(2k-1)+1$ excludes 127 twin-index pairs in this progression through $k=10^6$. Across all progressions, the general tests through multiplier 1,024 exclude **2,354 additional pairs**, leaving 3,565 after these tests. The written density and sieve arguments give infinite families without assuming that both indices are prime. [Proofs and replay](multiplier-tests.md) · [Earlier bounds posted as note #2664060](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2525888)

**December 10.** For R1.H2 we characterized every possible prime divisor below explicit bounds on both Pell numbers. The cubic test for the lower number eliminates 306 pairs through index one million that survived the earlier Robbins test. Both factor bounds are attained. [Odd-index proofs and examples](odd-indices.md)

**December 9.** We proved that 1,225 is the only square triangular number with an odd number of admissible decompositions. We also determined exactly when Barker's recurrence holds on four terms and bounded how often it can fail. [Proofs, generating-function consequences, and replay instructions](structural-results.md) · [Note #2197950 on the Left to Solve board](https://lefttosolve.com/api/desk/board?problem=oeis-a267297&since=2197949)

**December 1 interval.** Every square triangular number with index $138{,}549\le k\le140{,}000$ is a sum of two positive, nonconsecutive triangular numbers. This verifies 1,452 consecutive cases of Chai Wah Wu's conjecture beyond the published Pell search limit we located. The unrestricted conjecture remains open.

Write $T_j=j(j+1)/2$. For example, $1225=35^2=T_{49}$, and $1225=T_{19}+T_{45}=190+1035$. Wu conjectured that the only square triangular values without such a decomposition are $0,1,36,48{,}024{,}900$. [Original OEIS entry](https://oeis.org/A267297) · [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/statements/oeis-a267297.lean)

## Where the search began

The Pell numbers start with $P_0=0,\ P_1=1$ and satisfy $P_{n+2}=2P_{n+1}+P_n$. Number the square triangular values starting with $S_0=0$. Then $S_k=(P_{2k}/2)^2$, so $S_1=1,\ S_2=36,\ S_3=1225$.

RoaringRagnar's merged Lean reduction proves that for $k\ge2$, $S_k$ has the required triangular sum exactly when at least one of $P_{2k-1}$ and $P_{2k+1}$ is composite. The same reduction derives the proposed recurrence and generating function from the full classification. [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/reductions/oeis-a267297.R1.lean) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/104461)

Cosgrave and Dilcher encountered this pair of Pell primes in Theorem 2(c) of their 2013 paper. They reported a search below Pell index 188,856. In 2015 Eric Weisstein reported a search limit of **277,096** for prime Pell numbers. The OEIS comment on Pell-prime indices gives the older bound 100,000. We began with the pair at ordinary indices **277,097 and 277,099**. [Cosgrave and Dilcher, §4](https://www.fq.math.ca/Papers1/51-2/CosgraveDilcher-1.pdf#page=5) · [MathWorld search table, Pell prime row](https://mathworld.wolfram.com/IntegerSequencePrimes.html) · [OEIS A096650](https://oeis.org/A096650)

## Proof of the interval

Set $p=2k-1$. The odd lower indices $p$ range from 277,097 through 279,999. It suffices to exhibit compositeness of one member of each pair $P_p,P_{p+2}$.

1. If $d\mid n$, then $P_d\mid P_n$. Write $z=(1+\sqrt2)^d$. In any positive power of $z$, the coefficient of $\sqrt2$ is a multiple of the coefficient in $z$. Since $P_n$ is strictly increasing, an index divisor $2\le d<n$ gives a proper divisor $P_d$. Thus only ordinary twin primes $p,p+2$ can produce an exception.
2. Exactly **24** pairs survive the index test. For **19** of them we found a proper divisor of at least one Pell number. For instance, $29{,}389{,}453\mid P_{277259}$. Lean verifies the divisions, both inequalities on each divisor, and that the index sieve and the table cover all cases outside the five below. This establishes the required triangular sum for **1,447 indices**. One consecutive block is $138{,}895\le k\le139{,}559$. [Factor certificates](PellCertificates.lean) · [Theorems in the upstream definitions](Upstream.lean)
3. For the five remaining lower indices, set $N=P_p$ and compute the least nonnegative residue $r=2^{N-1}\bmod N$. Each $N$ is odd. Fermat's little theorem gives $r=1$ for every odd prime $N$. Each row below has $r\ne1$, proving compositeness. We computed the exact residues with GMP and reduced them modulo $1{,}000{,}000{,}007$ for display. This last step of the interval proof was checked outside Lean. [Exact-arithmetic verifier](fermat.c)

| Lower Pell index $p$ | Bits in $P_p$ | $r\bmod 1{,}000{,}000{,}007$ |
| ---: | ---: | ---: |
| 277,097 | 352,343 | 808,305,860 |
| 277,547 | 352,915 | 550,720,489 |
| 277,787 | 353,220 | 952,859,854 |
| 279,119 | 354,914 | 618,434,914 |
| 279,551 | 355,463 | 695,263,100 |

### Finding the divisors

There are two arithmetic progressions to search for prime factors of a prime-indexed $P_n$ in this interval. For odd $n=2m+1$, the doubling identity gives $P_n=P_{m+1}^2+P_m^2$. Consecutive Pell numbers are coprime by the recurrence, and $P_n$ is odd. Hence every prime divisor $q$ satisfies $q\equiv1\pmod4$.

In the finite field containing $\sqrt2$ modulo $q$, the ratio $(1+\sqrt2)/(1-\sqrt2)$ has order $n$. Its $n$th power is $1$ because $q\mid P_n$, the ratio differs from $1$, and $n$ is prime. For $q\equiv1\pmod8$, the ratio lies in the prime field, so $n\mid q-1$. For $q\equiv5\pmod8$, the $q$th power interchanges the two roots and inverts the ratio, so $n\mid q+1$. We searched these two progressions and tested divisibility by binary powering. The certificates use only the proper divisors found by this search.

## An explicit decomposition

At $k=138{,}630$, both neighboring indices 277,259 and 277,261 are prime. We constructed the triangular summands of the **212,256-digit** value $S_k$ and verified the equality in Lean.

Let $s=P_{277260}/2$, $x=2s-1$, and $y=2s+1$. Put $q=29{,}389{,}453=4333^2+3258^2$, $c=4333^2-3258^2=8{,}160{,}325$, and $d=2\cdot4333\cdot3258=28{,}233{,}828$. The following are positive odd integers.

$$
u=\frac{dx-cy}{q},\qquad v=\frac{cx+dy}{q}.
$$

Binary powering gives $s\equiv11{,}578{,}074\pmod q$, which makes both fractions integral. Since $c^2+d^2=q^2$, we get $u^2+v^2=x^2+y^2=8s^2+2$. Taking $i=(u-1)/2$ and $j=(v-1)/2$ gives $T_i+T_j=s^2$. The formal proof evaluates the integers exactly and checks $1\le i$ and $i+1<j$. [Explicit witness in Lean](PellCertificates.lean)

## Reproduce

From the repository root after `./lab setup`, run the following command. It reads the upstream statement and reduction at the pinned commit and compiles temporary modules under `.local/`. A fresh sparse checkout may fetch the two source files on the first run.

~~~sh
sh problems/oeis-a267297/check.sh
~~~

The upstream statement file declares the original open conjecture with a placeholder. The axiom reports for the lab theorems contain only `propext`, `Quot.sound`, and, in the interval proofs, `Classical.choice`.

To replay the five large tests with GMP and pkg-config installed, run these commands. The program checks one index at a time and exits successfully only when all five have a Fermat witness. Each modular exponentiation took about six CPU minutes on the lab machine.

~~~sh
cc -std=c11 -O2 problems/oeis-a267297/fermat.c \
  $(pkg-config --cflags --libs gmp) -o .local/a267297-fermat
.local/a267297-fermat
~~~

The open step is to rule out or exhibit another pair of prime Pell numbers $P_{2k-1},P_{2k+1}$ beyond the verified range. December 1, 2026.
