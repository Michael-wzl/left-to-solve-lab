# Recurrences and representation counts for A267297

December 9, 2026

Let $T_i=i(i+1)/2$. Write $S_0=0,S_1=1,S_2=36,S_3=1225,\ldots$ for the square triangular numbers in increasing order. Let $a_n=S_{m_n}$ be the $n$th term of A267297, starting at $n=1$. An index $k$ is omitted if $S_k$ cannot be expressed as a sum of two positive triangular numbers with nonconsecutive indices. Chai Wah Wu conjectured that the only omissions are $k=0,1,2,6$. Colin Barker proposed a recurrence and a rational generating function for the selected sequence. [OEIS A267297](https://oeis.org/A267297) · [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/statements/oeis-a267297.lean)

We prove that Barker's recurrence holds on a set of natural density one. In fact, among its first $X$ positions it can fail at most $O(X/(\log X)^2)$ times. We also determine which multiplicities are odd. **Only 1,225 has an odd number of admissible unordered decompositions.** Both conclusions allow for the possibility of further omissions. The exact four-exception conjecture remains open.

## When the recurrence holds

**Theorem 1.** For any $i<j<k<l$, the equality

$$
S_l=35S_k-35S_j+S_i
$$

holds if and only if $j=i+1$, $k=j+1$, and $l=k+1$. Consequently, the recurrence for $a_n$ holds at a four-term window exactly when the four raw indices $m_{n-3},m_{n-2},m_{n-1},m_n$ are consecutive.

The Pell parametrization gives $S_{u+2}=34S_{u+1}-S_u+2$. Subtracting two consecutive instances proves the forward recurrence on consecutive indices. It also gives $S_{u+1}>32S_u$ for all $u\ge0$, by monotonicity and the initial values. Suppose the displayed equality holds. If $l\ge k+2$, then $S_l>35S_k$ while $35S_j>S_i$. Thus $l=k+1$. Write $k=b+2$ and compare with the consecutive recurrence ending at $b+3$. It gives

$$
35S_j-S_i=35S_{b+1}-S_b.
$$

If $j\le b$, the left side is at most $35S_b$ and the right side exceeds $35S_b$. Therefore $j=b+1$ and then $S_i=S_b$, so $i=b$.

**Consequence for the original conjectures.** Barker's assertion at *every* $n>6$ is equivalent to the entire official conjecture, including Wu's classification and the proposed generating function. The first six selected indices are $3,4,5,7,8,9$. Theorem 1 now forces each subsequent selected index to exceed its predecessor by exactly one. Conversely, the merged upstream proof derives Barker's formulas from the classification. The lab verifies the initial indices against the official membership predicate. [Lean proof, `barker_iff_full_statement`](StructuralResults.lean) · [RoaringRagnar's upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/104461)

**How often can the recurrence fail?** Let $E(x)$ count omitted indices $0\le k\le x$. Write $P_0=0,P_1=1,P_{n+2}=2P_{n+1}+P_n$ for the Pell numbers. RoaringRagnar proved that for $k\ge2$ an omission is equivalent to simultaneous primality of $P_{2k-1}$ and $P_{2k+1}$. For $d\mid n$ we have $P_d\mid P_n$, as follows by taking the coefficient of $\sqrt2$ in a power of $(1+\sqrt2)^d$. Strict growth gives a proper divisor if $1<d<n$. Thus the two ordinary indices $2k-1,2k+1$ must themselves be twin primes. The classical upper-bound sieve for twin primes gives $E(x)=O(x/(\log x)^2)$. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/104461) · [Prime-index implication in Lean](PellCertificates.lean) · [Tao, the twin-prime upper bound](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

There are exactly $n$ selected indices from $0$ through $m_n$, so $n=m_n+1-E(m_n)$. Hence $m_n/n\to1$ and $m_n=n+O(n/(\log n)^2)$. Every jump $m_r>m_{r-1}+1$ skips at least one distinct omitted index. Each jump occurs in at most three four-term windows. By Theorem 1 the number of failures through $n=X$ is at most $3E(m_X)+O(1)=O(X/(\log X)^2)$.

## The generating function

**Theorem 2.** The ordinary generating function $F(z)=\sum_{n\ge1}a_nz^n$ has radius $\rho=17-12\sqrt2$. If there are finitely many omitted indices, $F$ is rational with denominator dividing $(1-z)(1-34z+z^2)$. If there are infinitely many, $F$ has the entire circle $|z|=\rho$ as a natural boundary, meaning it admits no analytic continuation through any point of that circle.

Put $\lambda=17+12\sqrt2$. The Pell formula gives $S_k=(\lambda^k+\lambda^{-k}-2)/32$. Since $m_n/n\to1$, we have $a_n^{1/n}\to\lambda$. Now put

$$
G(z)=(1-z)(1-34z+z^2)F(z).
$$

For $n\ge4$ the coefficient $g_n$ is $a_n-35a_{n-1}+35a_{n-2}-a_{n-3}$. Finitely many omissions make $g_n$ eventually zero. Infinitely many omissions produce infinitely many jumps. At every jump with $n\ge4$ we have $a_n>32^2a_{n-1}$ and $35a_{n-2}>a_{n-3}$, giving

$$
g_n\ \ge\ (1-35/32^2)a_n.
$$

Multiplication by a polynomial preserves convergence inside the disk. The lower bound on these coefficients gives the reverse inequality, so $G$ also has radius $\rho$. Its nonzero coefficients have density zero by Theorem 1 and the sieve bound. List their exponents as $r_1<r_2<\cdots$. Then $r_j/j\to\infty$. Fabry's gap theorem applied to $G(\rho z)$ gives the unit circle as its natural boundary. Any continuation of $F$ would continue $G$ by multiplication. [Puchta, *On Fabry's gap theorem*, p. 307](https://www.dml.cz/bitstream/handle/10338.dmlcz/107844/ArchMathRetro_038-2002-4_7.pdf#page=2)

In particular $F$ satisfies a nonzero homogeneous linear differential equation with polynomial coefficients (is *D-finite*) if and only if the omission set is finite. A D-finite function with positive radius can have finite-plane singularities only at zeros of the leading coefficient, and every rational function is D-finite. A finite set of additional omissions could still change the numerator of Barker's proposed formula.

## The only odd number of decompositions

Let $R_k$ count pairs $(i,j)$ with $1\le i$, $i+1<j$, and $T_i+T_j=S_k$. This counts each unordered decomposition once. The official statement allows equal positive indices. They give no square, since $2T_i=i(i+1)$ lies strictly between $i^2$ and $(i+1)^2$ for $i>0$.

**Theorem 3.** For every $k\ge2$, with $\tau(n)$ the number of positive divisors,

$$
2(R_k+2)=\tau(P_{2k-1})\,\tau(P_{2k+1}).
$$

Write $S_k=s^2=T_t$ and $M=4s^2+1$. Every prime factor of $M$ is $1\bmod4$, since $-1$ is a square modulo that odd prime. Ewell's formula says the number of ordered decompositions into two nonnegative triangular numbers is the number of $1\bmod4$ divisors of $M$ minus the number of $3\bmod4$ divisors. Here it is $\tau(M)$. Swapping indices pairs off the ordered decompositions. The pair $(0,t)$ contains zero. The identity $T_{s-1}+T_s=s^2$ identifies the only consecutive pair as $(s-1,s)$. These are exactly the two exclusions, and they are distinct for $k\ge2$. Now $2s=P_{2k}$ and Pell's Cassini identity gives $M=P_{2k-1}P_{2k+1}$. The two odd factors are coprime because their difference is $2P_{2k}$ and consecutive Pell numbers are coprime. Thus $\tau(M)$ factors as stated. [Ewell, Theorem 2](https://fq.math.ca/Scanned/30-2/ewell.pdf) · [Lean proof of the count](Multiplicity.lean)

For an odd positive $j$, write $(1+\sqrt2)^j=H_j+P_j\sqrt2$. The norm identity is $H_j^2+1=2P_j^2$. If $P_j=y^2$, Ljunggren's theorem about $H_j^2+1=2y^4$ gives $(H_j,y)=(1,1)$ or $(239,13)$. Strict growth identifies $j=1$ or $7$. A nonsquare has an even number of divisors, which pair off as $d,n/d$. For $k\ge2$ with $k\ne3,4$, both factors on the right of Theorem 3 therefore have even divisor counts. It follows that $R_k$ is even. [Steiner and Tzanakis on Ljunggren's equation](https://www.sciencedirect.com/science/article/pii/S0022314X05800290)

At $k=3$ the factors are $29$ and $169=13^2$, giving $R_3=1$. Its single decomposition is $1225=T_{19}+T_{45}=190+1035$. At $k=4$ the factors are $169$ and $985=5\cdot197$, giving $R_4=4$. The two smallest values $0,1$ have no admissible decomposition. Thus every A267297 term other than $1225$ has at least two. Knowing the parity still allows $R_k=0$.

## An infinite family satisfying Wu's membership condition

Neville Robbins proved that if $p>3$, $p\equiv3\bmod4$, and $q=2p-1$ is prime, then $q$ properly divides $P_p$. Here $p$ itself may be composite. Set $p=2k+1$. Every odd $k\ge3$ for which $4k+1$ is prime therefore has $S_k$ in A267297. For instance, at $k=140{,}295$ the two ordinary indices $280{,}589$ and $280{,}591$ are both prime. Yet $561{,}181=4k+1$ is prime and divides $P_{280591}$. This certifies membership beyond the December 1 interval. [Robbins, Corollary 1](https://www.fq.math.ca/Scanned/40-3/robbins.pdf#page=2)

This test reaches past any fixed finite sieve on the two ordinary indices. Take $D$ to be the product of its odd primes, using $D=1$ for the empty product. The residue $4D+1$ is coprime to $8D$. Dirichlet's theorem gives arbitrarily large primes $q\equiv4D+1\bmod 8D$. Then $k=(q-1)/4$ is odd and divisible by $D$, so $2k-1,2k+1$ avoid every prime in the finite sieve. Robbins still supplies a proper Pell divisor. The argument gives infinitely many survivors of each *finite* sieve. Infinitude of actual twin-prime index pairs is open. [Lean proof, `unbounded_sieved_membership`](StructuralResults.lean)

## Verification and provenance

Run `python3 problems/oeis-a267297/check_structure.py` after `./lab setup`. The script uses the pinned project toolchain and prints the axioms of every headline Lean theorem. It downloads five ATLAS source files (79,131 bytes total), verifies their SHA-256 checksums, and builds in a temporary directory. The source cache can be reused for offline replays once the required pinned Git objects are present. [Replay script](check_structure.py)

The official statement declares its open conjecture with `sorry`. The lab uses the type of that declaration to state the logical equivalence. For all eleven reported lab theorems, the only axioms in the proof dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

The Lean kernel checks the divisor-count identity, the parity classification, the link back to the official membership predicate, the recurrence test for the actual OEIS sequence, the implication from Barker's recurrence to the full official statement, and the unbounded prime-factor test. The quantitative sieve and analytic arguments above are written proofs. The public reduction supplies the original Pell parametrization and the membership criterion. The replay uses the ATLAS formalization of Jacobi's two-square count and the credited upstream formalization of the odd-index Pell-square theorem. The latter file identifies the work of MrSeizy, Pantelis Papageorgiou, Sky (ChironTheCentaur), and the underlying argument of Luo and Lin. [ATLAS Jacobi theorem](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/NumberTheory/JacobiTwoSquareCount.lean) · [Upstream Ljunggren formalization and credits](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/proofs/RefactorableNumber.no_three_consecutive_refactorable.R1.H2.lean) · [Project problem page](https://lefttosolve.com/p/oeis-a267297)

The OEIS entry, the project reduction, and the papers cited above supplied the prior results used here. A search by problem number, recurrence, and representation count did not locate these exact A267297 conclusions in earlier work. Priority beyond the sources checked is unestablished.
