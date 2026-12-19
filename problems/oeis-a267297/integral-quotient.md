# What congruences at both indices detect

December 19, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Denominators](integral-seven.md) · [Bounds for the fixed input](integral-bound.md)

Let $p=2k-1,q=2k+1$ be prime with $k\ge7$ odd. Use $\theta=\sqrt2$, $\alpha=1+\theta$, $\beta=\alpha^2$, $\delta=-\beta$, $\gamma=3+\theta$, $w=\gamma/\bar\gamma$. For $n=p,q$ put
$$
 \alpha^n=A_n+P_n\theta,\qquad Q=P_n,\qquad
 \epsilon=(2/n),\qquad e=e_n=(Q-\epsilon)/(2n).
$$
The periods $r_n,s_n$ are the first positive $a$ with $w^a\in\langle\beta\rangle$ and $w^{na}=\pm1$ respectively, modulo $Q$. Their ratio is 1 or $n$. The half power (H) is $w^{ne}=1\bmod Q$.

**Question.** Under (H) at both indices, must one ratio be large? In the nonvanishing case below, this is equivalent to asking whether a particular pair of congruences is impossible in the group
$$
 \mathcal K=\{u\in\mathbb Z[\theta,1/7]^\times:
       N(u)=1,\quad u\equiv1\bmod P_pP_q\}.
$$
The two coefficients of every element have only powers of 7 in their denominators. We determine the exact image of this group modulo the squares of the indices after taking Fermat quotients. We have no proof of the required impossibility.

## The difference of two quotients

Write $t^2=-3$ and take the coefficients $y_n,v_n$ defined modulo $n$ by
$$
 \gamma^{n^2-1}=1+n(x_n+y_n\theta)\pmod {n^2},\qquad
 (2+t)^{n^2-1}=1+n(u_n+v_n t)\pmod {n^2}.
$$
Here the subscript of $v_n$ denotes the index of the coefficient. Write $C_n(x)$ for the [signed character sum](integral-seven.md#what-one-other-prime-can-change) of a norm-one residue $x\bmod P_n$. It is additive under multiplication. We use the [norm-7 reciprocity identity](norm-seven.md#proof-of-the-return-statements)
$$
 C_n(w)=y_n-3v_n,\qquad C_n(\delta)=2\epsilon e\pmod n .
$$
The second identity follows by expanding $\epsilon P_n$ modulo $n^2$.

For any norm-one element $u$ integral at $n$, define $F_n(u)\in\mathbb F_n$ by
$$
 u^{n^2-1}=1+nF_n(u)\theta\bmod n^2.
$$
The reduction of $u$ modulo $n$ has order dividing $n-\epsilon$. The norm forces the constant coefficient of the quotient to vanish, and multiplication adds quotients. We have
$$
 F_n(w)=2y_n,\qquad F_n(\beta)=4\epsilon e.
$$
Indeed the first follows by conjugation. For the second, the Pell norm and $A_n\equiv1\bmod n$ give
$$
 \alpha^n\equiv(1+\epsilon\theta)(1+2ne\theta)\pmod{n^2}.
$$
The $\theta$ coefficients agree by definition, and the norms and the constant terms modulo $n$ determine the constant terms modulo $n^2$. Raise this congruence to $n$. The second factor disappears, and the first gives $\alpha(1+2n\epsilon e\theta)$ by the same identity or its conjugate. Divide by $\alpha$ and square.

By [descent](integral-seven.md#exact-denominator-when-only-7-is-allowed), every norm-one unit in $\mathbb Z[\theta,1/7]$ is $u=\pm\beta^m w^a$ with $a,m\in\mathbb Z$. Indeed clearing its denominator $7^d$ gives a primitive numerator of norm $7^{2d}$. The exponent $a$ is unique by the valuation at $(\gamma)$. For this $u$,
$$
 \boxed{F_n(u)-C_n(u^2)=
 (4\epsilon e m+2a y_n)-(4\epsilon e m+2a C_n(w))=6a v_n.} \tag{1}
$$
In particular, if $u\equiv1\bmod P_n$, then **the quotient at the index is determined by the exponent at 7**, even when $n\mid e$.

## An equivalent question using a single unit

Put $R=\operatorname{lcm}(r_p,r_q)$. With no half-power hypothesis, the exact image is
$$
 \boxed{(F_p,F_q)(\mathcal K)
   = (6R v_p)\mathbb F_p \ \times\ (6R v_q)\mathbb F_q .} \tag{2}
$$
Each factor on the right is either zero or the whole field.

**Proof.** For $u\in\mathcal K$ the exponent $a$ is a multiple of both return times. Equation (1) gives one inclusion. Conversely, at each index write $w^R=\beta^{h_n}\bmod P_n$. Choose $j\equiv-h_n\bmod n$ simultaneously by CRT. Then $\beta^{2j}w^{2R}\in\mathcal K$ since $\beta$ has order $2n$. Taking powers of this one element multiplies each quotient by the same integer. Since $2$ is a unit and $p,q$ are different primes, CRT gives the entire right hand side. $\square$

Now assume both half powers pass. For distinct neighbours $n,n'$ we have $n\nmid e_{n'}$. Indeed $\epsilon_q=-\epsilon_p$. Multiplying $\alpha^p$ by $\alpha^2$ modulo $p$ and $\alpha^q$ by $\alpha^{-2}$ modulo $q$ gives
$$
 P_q-\epsilon_q\equiv 2+4\epsilon_p\bmod p,\qquad
 P_p-\epsilon_p\equiv -2+4\epsilon_q\bmod q.
$$
Neither vanishes. As $s_{n'}\mid e_{n'}$ and $r_{n'}\mid n's_{n'}$, the other return time cannot contribute $n$ to $R$.

This proves a limitation of the joint condition. Under (H) the image in (2) is exactly the product of the two images obtained by imposing $u\equiv1\bmod P_n$ at just one index at a time. In particular, whenever both separate quotient conditions can be met, one common unit meets both.

Even if one of the $v_n$ vanishes, there is an exact denominator version. Under (H) with $n\nmid e_n$ for $n=p,q$,
$$
 r_p=s_p,\quad r_q=s_q
 \quad\Longleftrightarrow\quad
 \exists u\in\mathcal K\text{ with reduced denominator }7^d,\quad \gcd(d,pq)=1.
$$
Indeed $d=|a|$ is divisible by $R$, and $d=2R$ is attainable by the proof of (2). The assumptions give $n\nmid s_n$ and $n\nmid r_{n'}$. This is the simultaneous return step checked in [Lean](IntegralSeven.lean).

Consequently, under (H) with $n\nmid e_n$ and $v_n\ne0$ at both indices,
$$
 \boxed{
 \begin{aligned}
 &r_n=n s_n\text{ for at least one }n\\
 &\quad\Longleftrightarrow\quad
 \text{there is no }u\in\mathcal K\text{ with }
 F_p(u)=F_q(u)=1 .
 \end{aligned}} \tag{3}
$$
Indeed $n\nmid s_n$ in this case. In the exceptional cases (2) still holds, but the coordinate at $n$ may vanish because $v_n=0$ or $n\mid s_n$. Neither reason on its own proves the larger ratio.

One can phrase the missing step entirely over integers. Write $u=(A+B\theta)/7^d$ in lowest terms. The conditions on $u$ in (3) become
$$
 \begin{aligned}
 A^2-2B^2&=7^{2d},\\
 A+B\theta&\equiv7^d\bmod P_pP_q,\\
 (A+B\theta)^{n^2-1}&\equiv7^{d(n^2-1)}(1+n\theta)\bmod n^2
 \qquad(n=p,q).
 \end{aligned}
$$
For $d=0$ the quotients vanish by (1). A putative solution requires $a=\pm d$, so $6a v_n\equiv1\bmod n$ on both sides and $R\mid d$. If (H) holds, the [gcd bound](lift-returns.md#the-common-divisor-is-at-most-three) gives $\gcd(s_p,s_q)\mid3$. Under the assumptions in (3), existence would therefore require $d\ge r_pr_q/3$. This is only a lower bound. No upper bound on $d$ has been imposed.

## Exactly when can the ratio be changed?

Take any input $\xi$ of norm 7 with denominator a power of 7, and write $\xi=\gamma u$ with $u=\pm\beta^m w^a$. Its ratio is $x=\xi/\bar\xi=w u^2$. At a given index require
$$
 \xi\equiv\gamma\bmod n^2,\qquad C_n(x)=C_n(w). \tag{4}
$$
Then both terms on the left of (1) vanish. If $v_n\ne0$, we must have $2a+1\equiv1\bmod n$. The [period formula](integral-seven.md#exact-denominator-when-only-7-is-allowed) shows that **(4) preserves the ratio**, without (H). If also $n\nmid e$ and (H) holds, then $m\equiv0\bmod n$ by the character equation. Requiring $x^n=w^n$ in addition now forces $x=w\bmod P_n$, since the order of $w$ divides $ne$ and $n$ is coprime to $e$.

There is a converse. Assume (H) and $n\nmid e$ on both sides. Among indices with the larger ratio, **any chosen subset with $v_n=0$** can have its ratio changed to 1, preserving (4) and $x^n=w^n$ on both sides. All other ratios can be left unchanged.

To see this, put $T=\operatorname{lcm}(p-\epsilon_p,q-\epsilon_q,e_p,e_q)$. It is coprime to $pq$ by the cross congruences above and $q-p=2$. Choose $c>0$ with $c\equiv1\bmod 2T$, $c\equiv0\bmod n$ at each chosen index and $c\equiv1\bmod n$ at each other index. Put $a=(c-1)/2$. Choose $m\equiv0\bmod T$ with
$$
 4\epsilon e m\equiv(1-c)C_n(w)\bmod n\quad(n=p,q).
$$
Set $u=\beta^m w^a$. Then $C_n(u^2)=0$ and (1) gives $F_n(u)=0$. As $u\equiv1\bmod n$, binomial expansion gives $u\equiv1\bmod n^2$. The half powers give $x^n=w^n$ because $e\mid a$. Finally $n\nmid s_n$, so $n\mid c$ removes the larger ratio at precisely the chosen indices. $\square$

## Checks and limitation

The [replay](check_integral_seven.py) checks $v_n\ne0$ at all 14,738 indices of the 7,369 genuine pairs through $k=10^6$. Only $n=31$ divides its own $e_n$ there. Vanishing occurs outside this set, for example at the prime 38,629. The computation supplies no general nonvanishing theorem.

Here are exact joint congruences checked with $a=2R$, $u=\beta^m w^a$. In each row the last column generates the entire image in (2) under addition.

| $k$ | $a$ | $m$ | $(F_p,F_q)(u)$ |
|---:|---:|---:|:---|
| 9 | 185681072 | 0 | $(0,0)$ |
| 15 | 704002022465952 | 1488 | $(7,0)$ |
| 21 | 9482254604772908858421312 | 172 | $(25,0)$ |

These are checks of (2). None of these three pairs passes both half powers. A proof by (3) still has to exclude a full image under (H) in the nonvanishing case and handle the exceptions separately.
