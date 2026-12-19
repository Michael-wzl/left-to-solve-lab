# When a short period forces a prime index into the adjusted order

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Recurrence on the board, #2876956](https://lefttosolve.com/api/desk/board?problem=oeis-a267297.R1.H2&since=2875960)

Let $k\ge7$ be odd with $p=2k-1$ and $q=2k+1$ prime. Write $\alpha=1+\sqrt2$, $\alpha^n=A_n+P_n\sqrt2$ and
$$
 \gamma=3+\sqrt2,\quad w=\gamma/\bar\gamma,\quad
 \delta=\alpha/\bar\alpha,\quad Q_n=P_n,\quad D=Q_p Q_q.
$$
For $n=p,q$ let $\epsilon_n=(2/n)$ and $e_n=(Q_n-\epsilon_n)/(2n)$. The question is whether the two conditions
$$
 w^{n e_n}=1\bmod Q_n\qquad(n=p,q) \tag{H}
$$
force at least one of $p,q$ to divide the order $m$ of the [adjusted element](paired-seven.md#exactly-which-pell-powers-occur) $W$ modulo $D$.

**Partial result.** Take either index $n$ with nonzero target. If
$$
 w^{na}=1\ \text{or}\ -1\bmod Q_n,\qquad 1\le a,\qquad 7^a\le 10^6 Q_n ,
 \tag{1}
$$
then **$n\mid m$**. In fact the same index divides the order of $w^c/\delta^g$ for **every** $c$ and every $g$ prime to $n$. No factor of either Pell number is needed for this implication. In particular, under (H), suppose one such $Q_n$ is a product of two distinct primes $z_1,z_2$. Write
$$
 G=\gcd\big(z_1-(2/z_1),\,z_2-(2/z_2)\big).
$$
Then
$$
 \boxed{G\le \tfrac9{10}n^2+12n\quad\Longrightarrow\quad n\mid m.} \tag{2}
$$
This applies regardless of the size of the smaller prime. We also give a bound on the **product** of factors with a shared period, and an exact comparison at a shorter exponent on any such product.

**Follow-up.** The [counterexample at $k=9$](short-period.md) shows that neither neighbour need supply such a period. Both half powers fail there. The implication under (H) remains open. If $Q_p$ and $Q_q$ are prime and both targets are nonzero, (H) holds and neither index divides $m$. Proving the requested implication in that case would exclude precisely such a pair of Pell primes.

## Which local powers would have to agree?

Recall the [prediction](norm-seven.md#the-prediction). With $s^2=2,\ t^2=-3$ and $[s],[t]$ denoting coefficient extraction, put
$$
 C_n=\frac{[s]\,(3+s)^{n^2-1}-3[t]\,(2+t)^{n^2-1}}{n}\bmod n,
 \qquad j_n=\epsilon_n C_n/2\bmod n .
$$
Let $g$ be the product of the indices where $j_n=0$, with empty product 1. At an index where $j_n\ne0$, write $e_n=l u$ with $l=n^{v_n(e_n)}$ and choose a common $c$ satisfying
$$
 c j_n\equiv g e_n\pmod {nl}.
$$
These conditions use coprime moduli. Take $W=w^c/\delta^g$ and $m=\operatorname{ord}_D W$. When both targets vanish the [previous convention](paired-seven.md#zero-predicted-exponents) takes $c=0$.

**Projection lemma.** Fix $n$ with $j_n\ne0$ and assume $n\nmid m$. Let $B>1$ divide $Q_n$, allowing a product of prime powers. If $w^{na}=\tau\bmod B$ for a common sign $\tau\in\{1,-1\}$ and $a>0$, then
$$
 \boxed{l\mid a,\qquad w^a=\tau\delta^h\bmod B,\qquad
              h\equiv (a/l)j_n/u\bmod n.} \tag{3}
$$
This uses no half-power hypothesis. In particular, taking $B=Q_n$ and $a=e_n$ under (H) recovers the prediction. The point is that we can use much smaller $a$ or only part of the modulus.

**Proof.** The order of $\delta$ is $n$ at every prime of $Q_n$ and modulo $Q_n$, hence also modulo $B$. Write $c=l c_0$, so $c_0 j_n\equiv gu\bmod n$ and $n\nmid c_0$. If $v_n(a)<v_n(l)$, write $a=n^v d$ with $n\nmid d$. Then $na\mid cd$, so $W^{2d}=\delta^{-2gd}\bmod B$ has order $n$, impossible. Thus $a=l d$. Now
$$
 W^d=(w^a)^{c_0}\delta^{-gd}\bmod B,\qquad (W^d)^{2n}=1\bmod B.
$$
Its order divides $m$, so $(W^d)^2=1$. The two $n$th roots $\tau w^a$ and $\delta^h$ therefore agree after raising to $2c_0$. Cancel that power modulo $n$ to get (3).

Under (H) on **both** sides, for a nonzero target we have the more precise identity
$$
 n\mid m\quad\Longleftrightarrow\quad w^{e_n}\ne\delta^{j_n}\bmod Q_n. \tag{4}
$$
Indeed, if the prediction holds then $W^u=(w^{e_n})^{c_0}\delta^{-gu}=1$ modulo $Q_n$. At the opposite index $n'$ the order of $W$ divides $n'e_{n'}$ by (H). This is coprime to $n$ by the [gcd identity](lift-returns.md#the-common-divisor-is-at-most-three). Conversely use (3). In fact $W^{nu}=1$ on this side under (H), so $n$ can occur just once in $m$.

At a zero target, $W=w^c\bmod Q_n$. Under (H), the opposite side still contributes no $n$ to the order. Thus $n\mid m$ here exactly when the $n$-part of $\operatorname{ord}_{Q_n}w$ does not divide $c$. This can depend on how $c$ is chosen at an unconstrained index. If both targets are zero, $W=1$ by convention. The general claim for this convention would require ruling out (H) in that case. Both targets are nonzero at every genuine pair in the finite range below.

## A uniform lower bound for returns

The main arithmetic input is independent of (H), of $W$ and of the higher reciprocity calculation.

**Theorem.** For either index $n$ of a genuine pair, every relation
$$
 w^a=\pm\delta^h\bmod Q_n,\qquad a>0
 \quad\Longrightarrow\quad
 \boxed{7^a>10^6 Q_n.} \tag{5}
$$
Here $h$ is arbitrary. The theorem is computer-assisted with a fixed finite calculation independent of $n$. It strengthens the [earlier effective bound](lift-returns.md#why-returns-take-a-long-time) $a>n/4$. The earlier asymptotic result $a/n\to\infty$ has no effective starting index.

### Reduction to a binary quadratic form

Abbreviate $A=A_n,\ Q=Q_n,\ \lambda=\alpha^n=A+Qs$. We have $A^2-2Q^2=-1$ and $\lambda^2=2A\lambda+1$. Put $x+ys=\gamma^a\alpha^{-h}$. A positive sign in the relation gives $Q\mid y$ and a negative sign gives $Q\mid x$. Accordingly use
$$
 \eta=\gamma^a\alpha^{-h}\quad\text{or}\quad
 \eta=s\gamma^a\alpha^{-h}.
$$
In both cases the coefficient of $s$ is divisible by $Q$, so $\eta=u+v\lambda$ for integers $u,v$. The absolute norm is $r7^a$ for $r=1$ or 2 respectively.

Multiplication by any integer power of $\lambda$ preserves this form and the absolute norm. Choose a representative minimizing $|u|+|v|$. Its two coordinates are coprime. Indeed, a common prime would have its square dividing $r7^a$, so it would be 7. But at $s=3\bmod 7$ each of $s,\gamma,\alpha$ is nonzero. Neither coordinate vanishes, since then coprimality would make the absolute norm 1. Neither is divisible by 7, since otherwise the norm equation modulo 7 forces both to be.

The forward and backward neighbours are $(v,u+2Av)$ and $(v-2Au,u)$. Therefore
$$
 |u|\le |u+2Av|,\qquad |v|\le |v-2Au|.
$$
If $uv>0$, take $(U,V)=(|u|,|v|)$. If $uv<0$, interchange the absolute values. In the first case the second inequality gives $V\le AU$, and in the second the first inequality does. Changing the sign of the norm in the second case, we obtain
$$
 r7^a=U^2+2AUV-V^2>AUV,\qquad U,V>0,\quad V\le AU. \tag{6}
$$
The strict inequality follows from $V^2\le AUV$ and $U^2>0$. We have $n\ge17$, so $A\ge 1\,607\,521$, which already forces $a\ge2$. As $A>Q$, a violation of (5) gives $UV<2\,000\,000$.

### Finite certificate for all indices

Both implementations check the inclusive range $UV\le2\,000\,000$. They use the following necessary conditions.

1. The centre $2k$ is 6 modulo 12. Both indices exceed 7, so the 60 possible classes of $n$ modulo 840 come from $2k\pm1$ with $\gcd((2k-1)(2k+1),840)=1$ and $k=3\bmod6$.
2. We have $\gcd(U,V)=1,\ 7\nmid UV$. Parity in (6) fixes $r=1+(UV\bmod2)$.
3. Since $a\ge2$, the right-hand form in (6) is 0 modulo 49. In particular $A_n\equiv(V^2-U^2)/(2UV)\bmod49$.
4. Put
$$
 M=8\cdot3\cdot5\cdot11\cdot13\cdot19\cdot29\cdot31\cdot41
       \cdot71\cdot113\cdot281\cdot337\cdot3361.
$$
Direct modular powering gives $\alpha^{840}=1\bmod49M$ and $7^{840}=1\bmod M$. Check whether the form is congruent to $r7^i\bmod M$ for any $0\le i<840$.

[Python](check_order_seven.py) groups indices by $A_n\bmod49$, then performs **42,651,432** comparisons after the other filters. [C](check_order_form.c) generates $A_n$ by the linear recurrence, starts with the smaller coordinate, and enumerates offsets for the larger one modulo 49. It checks **64,282,668** orientations before coprimality, using an extra preliminary lookup modulo $3\cdot5\cdot11\cdot13\cdot19\cdot29$. Both give **zero survivors**. The largest product in the modular evaluation is below $2^{106}$, within the 128-bit type. A control outside the genuine classes is $n=1,U=5,V=4$, where the form equals 49. The restriction to genuine classes cannot simply be discarded in this certificate.

## Consequences for the adjusted order

Taking $B=Q_n$ in (3) and applying (5) proves (1) for the specified adjustment. The stronger statement for **all** adjustments has a short proof that avoids the character calculation. Suppose $w^{na}=\tau\in\{1,-1\}$ modulo $Q_n$, and the order $m'$ of $w^c/\delta^g$ modulo $D$ is prime to $n$, with $n\nmid g$. Then $w^{cm'}=\delta^{gm'}$, so $\delta\in\langle w\rangle$ modulo $Q_n$. In this cyclic group the $n$th roots of unity are precisely $\langle\delta\rangle$. Since $(w^{2a})^n=1$, we have
$$
 \tau w^a=(w^{2a})^{(n+1)/2}\in\langle\delta\rangle.
$$
Thus (5) forces $7^a>10^6Q_n$. This proves the stronger statement. Even if one predicted exponent vanishes, this argument still applies to every adjustment with $n\nmid g$.

Write $o_n=\operatorname{ord}_{Q_n}w$. If $j_n\ne0$ and $n\nmid m$, the same subgroup inclusion gives $n\mid o_n$. Taking $a=o_n/n$ gives the positive sign, so
$$
 \boxed{o_n>n\log_7(10^6Q_n)>n(9n/20+6).} \tag{7}
$$
For the last inequality use $Q_n>\alpha^n/3$, $\alpha^{20}>7^9$ and $10^6>3\cdot7^6$. If both targets are nonzero and (H) holds, the two raw orders have gcd dividing 3. Consequently avoiding both prime indices in $m$ requires
$$
 \operatorname{ord}_D(w)>\frac{pq}{3}
        \log_7(10^6Q_p)\log_7(10^6Q_q).
$$
These are constraints on the order of the original input $w$. The order in the question is that of $W$.

### Two prime factors, with no size cutoff

Suppose $Q_n=z_1z_2$ with distinct primes, put $\sigma_i=(2/z_i)$ and write
$$
 z_i=\sigma_i+2nd u_i,\qquad d=G/(2n),\qquad \gcd(u_1,u_2)=1 .
$$
Here $\sigma_1\sigma_2=\epsilon_n$ from the Pell residues modulo 8. Expansion gives
$$
 e_n=dB,\qquad B=\sigma_1 u_2+\sigma_2 u_1+2nd u_1u_2,\qquad
 \gcd(B,u_i)=1.
$$
At $z_i$ the element $w^{nd}$ has order dividing $2u_i$ by the order of the local norm-one group. Under (H) it also has order dividing $B$. If $B$ is odd it is therefore 1 at both primes. If $B$ is even both $u_i$ are odd, so
$$
 w^{nd}=(w^{nd})^{u_i}=(7/z_i)\bmod z_i
$$
by the [local norm formula](norm-seven.md#why-the-sign-is-positive). The two signs agree because $(7/Q_n)=1$, using $Q_n=1\bmod4$ and $Q_n=1\bmod7$. Thus the sign is global in both cases. This agreement is what lets us apply (5) to the whole product at $a=d$.

If $G\le 9n^2/10+12n$, then $d\le9n/20+6$, so $7^d<10^6 Q_n$. Equation (1) gives (2). More generally, $n\mid m$ follows if $7^d\le10^6 Q_n$ **or** $n\mid B$, since in the latter case $n^{v_n(e_n)}$ does not divide $d$.

For factors of the same splitting sign, $G$ divides $|z_1-z_2|$, so the same explicit cutoff applies to the gap. The [earlier argument](lift-returns.md#which-factorizations-does-this-exclude) already ruled out (H) for any fixed quadratic cutoff at sufficiently large indices, without specifying a starting point. Here the conclusion concerns $m$, and the cutoff applies at **every** genuine index. For example, $P_{17}=137\cdot8297$ gives $d=4$. The local half power at 137 is 1, while the full half power at $P_{17}$ fails. This illustrates the distinction between the local and full hypotheses.

### Products of factors with a common period

Suppose $n\nmid m$ at a nonzero target. Let $B>1$ be any divisor of $Q_n$ with $w^{na}=\pm1\bmod B$. Put $c_1=(\log7)/2$, $c_2=\log((3+\sqrt2)/\sqrt7)$ and $\rho=\log\alpha$. Then
$$
 \boxed{(\log B)^2\le (\log7)(\log\alpha)\,na,\qquad
                  \log B=o(\sqrt{na})\quad(na\to\infty).} \tag{8}
$$
This bounds the entire product sharing the sign. It does not require any single factor to have logarithm comparable to $n$. For a mixed set of signs apply it with $2a$. Under (H), for example, every prime $z\mid Q_n$ with $\gcd(ne_n,z-(2/z))\mid na$ contributes to the positive-sign product. Its entire power in $Q_n$ contributes, since the kernel of reduction has order a power of $z$ and $z\nmid ne_n$.

By (3) the lattice generated by $(0,n),(a,-h)$ consists of relations $w^i\delta^j=\pm1\bmod B$. It has determinant $na$. As in the [height argument](lift-returns.md#the-sharper-bound), any nonzero vector in it satisfies
$$
 c_1|i|+|c_2 i+\rho j|\ge\log B.
$$
To see this, negate the vector if needed so $i\ge0$. One coordinate of $\gamma^i\alpha^j$ is divisible by $B$. Neither coordinate vanishes, by evaluation at $s=\pm3\bmod7$ if $i>0$ and the powers of $\alpha$ if $i=0$. Hence one of its two real absolute values is at least $B$. Transform the lattice by the two linear forms $c_1 i\pm(c_2 i+\rho j)$. Its shortest nonzero vector in the maximum norm has length at least $\log B$. Disjoint open squares of that side length around its points give $(\log B)^2\le2c_1\rho\,na$.

For the asymptotic, suppose $\log B\ge\eta\sqrt{na}$ along an unbounded sequence for some fixed $\eta>0$. In the original lattice a shortest Euclidean vector then has length $\gg_\eta\sqrt{na}$ by the preceding height bound, and $O(\sqrt{na})$ by the elementary lattice area bound. It is primitive in the lattice. Extend it to a basis and reduce the component of the second vector parallel to the first to at most half the first length. The perpendicular component is $na$ divided by the first length. Both vectors are now $O_\eta(\sqrt{na})$.

For those basis vectors $(i,j)$ take $\pm w^i\delta^j$, choosing signs to obtain 1 modulo $B$. The two resulting numbers are multiplicatively independent, by the nonzero determinant and the valuation of $w$ at the prime over 7. They belong to a fixed finitely generated group, have heights $O_\eta(\sqrt{na})$, and their maximum height tends to infinity. By [Corvaja and Zannier, Corollary 1 and equation (1.3)](https://arxiv.org/pdf/math/0311030#page=2), the common vanishing of the two numbers minus 1 contributes $o(\sqrt{na})$ in normalized logarithmic weight. The ideal $(B)$ already contributes at least $\log B$, a contradiction. There is no effective threshold in this asymptotic assertion.

## A case where the sampled half powers all pass

For $k=23\,529$ the indices are $47\,057,47\,059$, the least nonnegative $c$ is $1\,581\,757\,982$ and $g=1$. If a sampled prime $z\mid Q_n$ passes $w^{ne_n}=1\bmod z$, put
$$
 a=\gcd(e_n,(z-(2/z))/n).
$$
The local group order gives $w^{na}=1\bmod z$. If $n\mid e_n/a$ the divisibility condition in (3) fails. Otherwise the predicted exponent at this time is $h=j_n/(e_n/a)\bmod n$. Here are two of the three sampled factors. Coordinates are coefficients of $1,s$ modulo $z$.

| $n$ | $z$ | $a$ | $h$ | $w^a$ | $\delta^h$ |
|---:|---:|---:|---:|---:|---:|
| 47057 | 2164621 | 46 | 4131 | (1439600, 2020139) | (1645350, 100143) |
| 47059 | 94117 | 1 | 40191 | (67228, 53782) | (38582, 9533) |

Both comparisons fail, so **both indices divide $m$**, even without knowing the full half powers. The third factor $4\,423\,357$ at the lower index also passes the local half power. Separate full calculations then show that (H) fails on both sides. This is an example of the local obstruction and does not establish the simultaneous hypothesis.

## Verification and counts

[OrderSeven.lean](OrderSeven.lean) checks group lemmas for the projected powers, the implication from a forbidden short return to divisibility of the adjusted order, the two changes of coordinates, the reduction inequalities and the final size bound given the finite exclusion. The quadratic ring translation, the semiprime sign argument and (8) are written proofs. The modular sieve for (5) runs in Python and independently in C. The Lean proof of the consecutive range for H2 remains at $k=11\,480$.

The [checker](check_order_seven.py) separates the following claims.

* For every local order witness it checks primality and divisibility, forms $W$ and verifies that $W^{S/n^{v_n(S)}}\ne1\bmod z$ with $S=z-(2/z)$. This proves $n\mid m$ without (H).
* Among the previous 10,761 small prime records, three interval records and 14 wider records, 2,075 of the 10,778 local half powers pass. At **561** pairs all the sampled half powers pass. At **39** of those there is at least one sampled prime on each side. These counts describe a sample of divisors.
* A [wider scan](order-factors.txt) supplies 294 further witnesses at 270 pairs. The 270 include 12 previously covered by full powers and 258 new exclusions. All 294 additional local half powers fail. The scan used $2^{23}<\ell\le2^{27}$ in $z=\ell n\pm1$ at 1,627 pairs, namely the first 60 previous power cases and the 1,567 previously unclassified cases. Each stored row gives $k,n,z$.
* In total we prove an index divides $m$ at **5,987** pairs, with both indices certified at **2,058** of those. A further 73 pairs have [earlier full prediction failures](paired-seven.md#checks-and-scope) and no order witness in this data. At these pairs (4) proves the requested implication conditionally on (H).
* The [seven full half-power records](order-half.txt) include both sides at $k=23\,529$ and the lower indices at $k=50\,751,51\,921,53\,061,53\,331,54\,249$. All seven fail. The latter five pairs were previously unclassified. [GMP code](pell_lift.c) computes $w^{ne_n}$ by traces and tests equality of the full coefficient pair with $(1,0)$. The rows give $n$, the bit length of $Q_n$, the coefficients modulo $10^9+7$, and the verdict. A separate calculation by direct squaring reproduced both records at $k=23\,529$.

Thus the implication and the exclusion of two Pell primes are verified by these arguments at **6,065 of the 7,369** genuine pairs through $10^6$. All 641 such pairs through $k=54\,830$ are included. The [1,304 unclassified pairs](order-remaining.txt) start at $54\,831$. This list replaces the earlier offset into the historical list because the additional exclusions are scattered. There is no assertion that any unclassified pair passes (H).

### Replay

From the repository root, the first four commands check the formal steps, both versions of the bounded enumeration, the recorded divisor witnesses and the saved power diagnostics. Use `--forms-only` for just the Python enumeration. The last three commands rebuild the searches, the local sample counts and the seven new half powers. They take substantially longer. The [previous replay](paired-seven.md#replay) regenerates the earlier full powers.

~~~sh
./lab lean problems/oeis-a267297/OrderSeven.lean
python3 -B problems/oeis-a267297/check_order_seven.py
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/check_order_form.c -o .local/order-form
.local/order-form
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/pell_lift.c $(pkg-config --cflags --libs gmp) -o .local/order-power
cc -std=c11 -O3 -Wall -Wextra -Werror problems/oeis-a267297/scan_factors.c -o .local/order-scan
python3 -B problems/oeis-a267297/check_order_seven.py --scan .local/order-scan --half .local/order-power
~~~

## Remaining obstacle

When the targets are nonzero, a simultaneous pass without a forbidden index would force long raw orders on both sides by (7). If composite, each side would also have to avoid concentrating too much of its factorization at short common periods by (8). Nothing here contradicts two long orders dividing $p e_p$ and $q e_q$. In particular, no estimate above forces a short period for a prime Pell modulus. This is the gap in the universal argument.
