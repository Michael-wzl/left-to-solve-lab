# One additional norm solution at either Pell neighbour

January 1, 2027 · [Left to Solve R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Previous count](correlation-tests.md#how-many-solutions-are-already-accounted-for)

**The universal existence question remains open.** For each genuine pair, it is equivalent to asking for one square strictly between two known solutions of a quadratic expression. Lean checks the equivalence of this last question with the pinned R1.H2 statement. The link to the original cyclotomic norm solutions uses the earlier written proof. No half-power assumption is needed.

Let $k\ge7$ be odd with $p=2k-1$ and $q=2k+1$ prime. Write
$$
 (1+\sqrt2)^j=A_j+P_j\sqrt2,\qquad
 a=A_k,\quad h=P_k,\quad W=P_{2k}=2ah,\quad D=P_pP_q.
$$
For these $k$ the statements below are equivalent.

1. At $n=p$ or $q$ there is an additional integral solution of $\rho\bar\rho=P_n^2$ in the field fixed in $\mathbb Q(\sqrt2,\zeta_n)$ by simultaneously negating $\sqrt2$ and inverting $\zeta_n$, outside the [reference family](sparse-cyclic.md). One may also require zero first moment.
2. At least one of $P_p,P_q$ is composite.
3. At one of the two indices $n$, there is a representation of $P_n$ as a sum of two integer squares different from $P_k^2+P_{k\pm1}^2$ even after changing signs or interchanging coordinates. Use the sign of $n-2k$.
4. There is a third representation of $D$ as a sum of two squares, apart from signs and interchange.
5. There is an integer $t$ with
$$
 \boxed{0<t<W-2h^2,\qquad 1+t(2W-t)\ \text{a square}.}
$$

The endpoints always give squares. At $k=9$, $W=2744210$ and $W-2h^2=803760$. The first interior solution is $t=10584$, giving
$$
 240785^2+2733626^2=2744210^2+1 .
$$
The [checker](check_extra_norm.py) finds exactly six interior squares in this example. The corresponding single-side question has solutions on both sides,
$$
 408^2+985^2=320^2+1017^2,\qquad
 985^2+2378^2=1703^2+1930^2 .
$$

## The two-integer version

**1 and 2.** This is [Theorem 4](correlation-tests.md#how-many-solutions-are-already-accounted-for). For prime $P_n$ the reference family exhausts all solutions up to sign. For a composite $P_n$ a Jacobi sum construction adds solutions, including some of zero moment. Thus a new two-square representation will certify the existence of a new cyclotomic solution even if we never expand the latter.

**2 and 3.** The identities $a^2-2h^2=-1$ and $P_{k\pm1}=a\pm h$ give the Gaussian integers
$$
 L_-=h+i(a-h),\qquad L_+=h+i(a+h)
$$
of norms $P_p,P_q$. Each is coprime to its own conjugate. For example
$$
 (h+ih)L_- -ia\bar L_-=1,\qquad
 (2h+a)L_+ +(a+h)(1-i)\bar L_+=1 .
$$
For such an $L$, primality of $L\bar L$ in the rational integers is equivalent to primality of $L$ in the Gaussian integers. The forward implication follows from multiplicativity of the norm and unique factorization. Conversely, if $L$ is prime and divides a rational integer then $\bar L$ does too, so their product divides that integer. Applying this to a product of two rational integers proves primality of $L\bar L$.

If $L$ is prime, any Gaussian integer of the same norm must be divisible by $L$ or $\bar L$ and hence associated to one of them. Otherwise write $L=uv$ with both factors nonunits. Then $u\bar v$ has the required norm and neither $L$ nor $\bar L$ divides it, by cancellation and coprimality. This proves 2 and 3 also when the composite has repeated prime factors.

**3 and 4.** The two norms are coprime. Indeed with $S=a^2+2h^2$,
$$
 P_p=S-W,\qquad P_q=S+W,\qquad (S+3ah)P_p-ahP_q=S^2-2W^2=1.
$$
An extra representation at either prime index can therefore be multiplied by the other Gaussian integer without restoring divisibility by either orientation of the first. If both norms are prime, every representation of $D$ uses one orientation of each factor. The two standard classes are
$$
 L_-L_+=1+iW,\qquad L_-\bar L_+=a^2-2ih^2.
$$

**4 and 5.** Take $Y$ to be the larger absolute coordinate. The two displayed classes have $Y=W$ and $Y=2h^2$, the extreme possible values. Take $t=W-Y$. See the [interval proof and bounds](interior-square.md).

## What the attempts to construct a third point show

We tried changing the coefficients of known norm solutions, using sparse formulas in Pell terms on either side or at the product, and searching near the two standard points. The following are **necessary** conditions on an extra solution.

* [Cyclic arrays](sparse-cyclic.md). After clearing any list of the standard denominators, let $b$ count the nonzero coefficients of their product and $u$ those of the resulting numerator. Then $u+b\ge2+\lceil\log_2 n\rceil$. Even dividing out arbitrarily many reference factors, a new array must retain at least $1+2(\lfloor\log_3 n\rfloor+1)$ nonzero coefficients. At 17 the two [explicit extra arrays](correlation-witnesses.txt) retain all 17 positions after clearing any one or two denominators.
* [Pell formulas](sparse-gaussian.md). An extra representation of $P_n$ or $D$ needs at least $\tfrac12\log_2 k-O(\log\log k)$ signed Pell or companion terms across its two coordinates, even with freely chosen term indices. A bounded sum of products of arbitrary powers from any fixed finite list of algebraic numbers can succeed at only finitely many genuine pairs.
* [Distance from the endpoints](interior-square.md#bounds-at-both-endpoints). For $X^2+Y^2=D$, $0<X<Y$, put $r=(S-X-Y)/2$. A third point satisfies $t\gg\sqrt{k}/\log^{7/2}(2k)$ and $r\gg k/\log^3(2k)$. Either parameter must grow at least exponentially in $k$ along any sequence on which its squarefree part stays bounded.

These bounds explain which constructions cannot give a uniform proof. They do not prove the existence of a third point in the remaining interval.

## Explicit larger examples

For three [previous divisors](ray-factors.txt), the following formula gives the full new coordinates using only small parameters and the Pell recurrence. Put $s=n-2k$ and
$$
 X+iY=L_s\,\frac{(u-iv)^2}{u^2+v^2}.
$$

| $k$ | $n$ | $u$ | $v$ | $X\bmod 1000000007$ | $Y\bmod 1000000007$ |
|---:|---:|---:|---:|---:|---:|
| 239121 | 478243 | 21104948 | 1338923 | 850870358 | 486223675 |
| 305535 | 611071 | 16696069 | −13596564 | 913263067 | 40469424 |
| 324171 | 648341 | 18762283 | −443852 | 690247603 | 427868047 |

The checker compares the **full integers** for integrality, norm, distinctness and the two endpoint identities after multiplication by the opposite Gaussian factor. The residues are for identification. These are examples within previous coverage. At the last two indices $n>585728$, the explicit sparse bound rules out an expression for the two coordinates using six or fewer signed Pell or companion terms in total.

## Nine more existence checks

The first nine entries of [the previous list](ray-remaining.txt) have $k$ equal to
$$
 90375,\ 90399,\ 90879,\ 91659,\ 92451,\ 93081,\ 94431,\ 94695,\ 95289.
$$
At each, [the exact GMP computation](check_extra_norm.c) gives $2^{P_p-1}\ne1\bmod P_p$ with $p=2k-1$. The lower Pell number is therefore composite. This proves existence of additional solutions at that side by the equivalences above, without finding a divisor or writing the solution out. At $p=180749$ for example, every such array has at least 25 nonzero positions even after dividing by any product of the reference factors. The [record](extra-fermat.txt) gives $p$, bit length, a residue tag modulo $1000000007$ and the verdict. The test compares the full residue to 1 before computing the tag.

Combined lab coverage reaches **6223 of 7369** genuine pairs through $k=10^6$, including all 1027 through $k=95648$. The [1146 remaining cases](extra-remaining.txt) start at 95649. This updates the earlier ledger and does not replay every historical exclusion. The nine new lab checks are within the [previously reported Pell-prime search range](https://mathworld.wolfram.com/PellPrime.html). They are independent computations, with no claim of extending that published search.

## Replay and scope

From the repository root after the lab setup, the first command checks the examples and ledger and compiles the Lean bridge. The last two commands additionally recompute all nine full-size residues, one at a time.

~~~sh
d=problems/oeis-a267297
python3 -B "$d/check_extra_norm.py" --lean
cc -std=c11 -O3 -Wall -Wextra -Werror "$d/check_extra_norm.c" $(pkg-config --cflags --libs gmp) -o .local/check-extra-norm
python3 -B "$d/check_extra_norm.py" --fermat .local/check-extra-norm
~~~

* [ExtraNorm.lean](ExtraNorm.lean) proves the Gaussian criteria and coprimalities. [InteriorSquare.lean](InteriorSquare.lean) proves the equivalence with the open interval.
* [ExtraNormH2.lean](ExtraNormH2.lean) uses the [earlier prime-index proof](PellCertificates.lean) to prove all three reductions equivalent to H2. The checker extracts exactly the definitions of `baseUnit`, `B`, `pellNumber` and `H2` from the [pinned upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/d6c777118f9f5f4a2c2a7c814df451d732472696/reductions/oeis-a267297.R1.lean). It checks the axiom reports. It does not assume H2 or compile the rest of that upstream file.
* The earlier equivalence with cyclotomic solutions, the sparsity arguments and the distance estimates are written proofs. The large computations use GMP outside Lean.

**Remaining problem.** Prove that the open interval in (1) of the [square test](interior-square.md#exact-interval) contains a hit for every genuine pair, or exhibit a pair with none.
