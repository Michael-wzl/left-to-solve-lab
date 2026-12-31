# Counting short returns by a determinant

December 31, 2026 · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2) · [Consequences for two long periods](long-ratio.md)

Let $\theta^2=2$, $\alpha=1+\theta$, $\alpha^n=A_n+P_n\theta$, and set
$$
 \delta=-\alpha^2,\qquad w=\frac{3+\theta}{3-\theta},\qquad Q_n=P_n .
$$
Work in $\mathbb Z[\theta,1/7]$. Congruences are coefficientwise. Positive real values and logarithms use $\theta=\sqrt2$. The first return $r_n$ is the least $a>0$ for which $w^a=\pm\delta^j\bmod Q_n$ for some $j$. The earlier [application of Corvaja and Zannier](lift-returns.md#why-the-asymptotic-bounds-are-stronger) gives $r_n/n\longrightarrow\infty$. Here we obtain a power improvement with an exceptional set.

**Theorem.** For $X\ge 2$ and real $L,H\ge1$, count primes $n>7$ in $[X,2X]$ for which there are
$$
 G\mid Q_n,\qquad G\ge Q_n^{1/H},\qquad
 1\le a\le LX,\qquad w^a\equiv\pm\delta^j\bmod G
 \quad\text{for some }j\in\mathbb Z .
$$
The number of such indices is
$$
 \boxed{\ll L^3 H^{10}\log(2X).} \tag{1}
$$
The implied constant is independent of all three parameters. The divisor, exponent, Pell power and sign may all vary with the prime. No half-power or twin hypothesis is required.

In particular, for every fixed $0<\eta<1/3$, at most $O_\eta(X^{1-3\eta}\log(2X))$ such primes have $r_n\le n^{4/3-\eta}$, by taking $H=1$ and $L=2^{4/3}X^{1/3-\eta}$. Taking $L$ a fixed multiple of $X^{1/3}/\log X$ gives only $O(X/(\log X)^2)$ exceptions among primes in the interval. This last estimate alone would be too large on the conjectural scale of twin primes.

**Idea.** A small return on a large divisor gives a point $(U,V)$ with two coordinates congruent to 1. Many points of similar sizes would make an interpolation determinant divisible by more than its size permits. We then have to count points on the resulting curve, whose coefficients are uncontrolled. A lower bound for linear forms in two logarithms forces the points close to each dominant balance to lie *exactly* on a line in logarithmic coordinates. Curvature controls intersections with these lines, except on components that are lines themselves. Coprimality of the Pell numbers handles those components.

## 1. The points and their sizes

Put $\rho=\log\alpha$ and $\lambda=\log|\delta|=2\rho$. For each counted prime choose one witness and set
$$
 U=\delta^n,\qquad V=\tau w^a\delta^b,\qquad U\equiv V\equiv1\bmod G,\qquad \tau=\pm1 .
$$
Indeed $\alpha^n$ is scalar modulo $Q_n$, so $\delta^n=1$ there by taking the ratio with its conjugate. Also $Q_n$ is odd and $Q_n\equiv1\bmod7$ by $\alpha^6\equiv1\bmod7$ and $n\equiv\pm1\bmod6$. At any prime dividing $Q_n$, $\delta$ has order exactly $n$ since its second coefficient is $-2$. Thus the $Q_n$ at different primes $n$ are pairwise coprime.

Define
$$
 u=\log|U|=\lambda n,\qquad v=\log|V|=a\log w+b\lambda .
$$
Adding multiples of $n$ to $b$ allows $|v|\le \rho n$. In particular $0<u<4X$, $|v|<2X$, $|b|\ll LX$. Conjugation inverts both $U,V$. We may assume $L^3 H^{10}<X$ since otherwise (1) is trivial, and $X$ sufficiently large. We have
$$
 \log G\ge X/(2H)
$$
by $\sqrt8 Q_n=\alpha^n+\alpha^{-n}$.

## 2. Interpolation with a common divisor in each row

Take
$$
 d=\lceil128LH\rceil,\quad l=\lceil128H\rceil,\quad
 N=(d+1)(l+1)-1 .
$$
Separate the signs of $V$. Partition the ranges of $n,a,v$ into intervals of widths
$$
 \Delta_n=\frac{X}{128Hd},\qquad
 \Delta_a=\Delta_v=\frac{X}{128Hl}.
$$
The number of boxes is
$$
 O\big((LH^2)(LH^2)H^2\big)=O(L^2H^6).
$$

**Claim.** The points of each box lie on a nonzero real polynomial $P(|U|,|V|)=0$ of bidegree at most $(d,l)$, meaning degree at most $d$ in the first coordinate and at most $l$ in the second.

Take any $N$ rows of the box. Use columns $U^iV^j-1$ for $0\le i\le d$, $0\le j\le l$ except $(0,0)$. Denote the determinant by $\Delta$. Each row is divisible in the ring by its own $G$, so $D=\Delta\bar\Delta$ is divisible by $(\prod G)^2$ in $\mathbb Z[1/7]$.

Expand multilinearly in the columns. At most one column can contribute its constant term, since two constant columns give zero. Each remaining determinant uses the full monomial rectangle with exactly **one monomial omitted**, including the possibility of omitting 1. The expansion of $\Delta$ has at most $B=2^N N!$ signed products.

For a product $m$ write $W_m$ for its log absolute value and $a_m$ for its total exponent of $w$. With $n_0,a_0,v_0$ reference values in the box, each weight is a sum of all but one of $i\lambda n_0+jv_0$, up to error $N(2d\Delta_n+l\Delta_v)$. The omitted weights range over an interval of length at most $4(d+l)X$. Likewise $a_m$ sums all but one of the $j a_0$, plus an error in $[0,Nl\Delta_a]$ if $a_0$ is the minimum. Thus
$$
 \begin{aligned}
 \max W_m-\min W_m &\le 4(d+l)X+2N(2d\Delta_n+l\Delta_v),\\
 J:=\max a_m-\min a_m &\le l LX+Nl\Delta_a .
 \end{aligned} \tag{2}
$$

The conjugate products have log weights $-W_m$. Every product with a conjugate has exponent of $w$ between $-J$ and $J$, so $7^J D$ is integral since $w^{\pm1}=(11\pm6\theta)/7$ and $\delta$ is an algebraic unit. Being rational, it is an integer. As $7\nmid\prod G$, a nonzero determinant would give
$$
 \begin{aligned}
 NX/H &\le 2\sum\log G \le \log|7^J D|\\
 &\le 2\log B+\max W_m-\min W_m+J\log7\\
 &\le 2\log B + 12dX+8NX/(128H).
 \end{aligned} \tag{3}
$$
The last inequality uses $lL\le2d$ and $\log7<2$. Since $N\ge128Hd$ and $2\log B\le2N\log(2N)\le NX/(2H)$ for large $X$ (recall $H\le X^{1/10}$ and $N\ll LH^2$), (3) is impossible.

All maximal minors therefore vanish. If there are fewer than $N$ rows, dependence is automatic. The columns are independent as formal polynomials, so a nonzero relation yields the claimed polynomial. The signs are fixed in the box since $U$ is negative at odd $n$.

## 3. From approximate ties to exact lines

We show that the polynomial in each box accounts for at most $O(dl^3\log X)$ indices. The argument below is uniform in its coefficients.

We use [Matveev's bound as stated in Bilu, Gómez, Gómez and Luca, Theorem 3.1](https://nyjm.albany.edu/j/2020/26-32v.pdf#page=4). For $|m|,|b|\le X^5$ and $(m,b)\ne(0,0)$ it gives, with an absolute constant $C$,
$$
 \big|m\log w+b\log|\delta|\big|>X^{-C}. \tag{4}
$$
The two positive algebraic numbers are totally real and multiplicatively independent. The valuation of $w$ at the prime $(3+\theta)$ is 1, whereas $\delta$ is a unit of infinite order. A zero coefficient in (4) is immediate. Increase $C$ if necessary.

Write $P(x,y)=\sum c_{ij}x^iy^j$, retaining only nonzero coefficients. For a point $x=e^u$, $y=e^v$ put
$$
 W_{ij}=\log|c_{ij}|+iu+jv,\qquad R=(C+30)l\log X.
$$
Call terms within $R$ of the maximum active. Two terms are within $\log N$ of the maximum, since the largest is cancelled by at most $N$ others. We can assume $N+1<X$.

**Geometry of the maximum.** For a fixed $j$ the upper envelope of $\log|c_{ij}|+iu$ has at most $d$ breakpoints since its slopes increase. Discard indices with $u$ within $2R$ of one of these breakpoints for any $j$. This costs $O(dlR)$ since $u=\lambda n$. At a remaining point no two active terms have the same $j$. Otherwise the leader in that row and a second term would meet within distance $R$ in $u$, forcing a breakpoint by then.

Call a point in the $(u,v)$ plane a vertex if three maximizing exponent pairs $(i,j)$ there are not collinear. There are at most $2dl$ vertices. Indeed at a vertex the convex hull of the maximizing pairs has area at least $1/2$ by the integer determinant formula. For two different vertices $A,B$, every maximizing pair $e$ at $A$ and $f$ at $B$ satisfies
$$
 (e-f)\cdot(A-B)\ge0
$$
by adding the two optimality inequalities. Thus the two hulls have disjoint interiors, and all lie inside the rectangle of area $dl$. Discard indices with $u$ within $2lR$ of the first coordinate of a vertex, costing $O(dl^2R)=O(dl^3\log X)$.

An edge here means an open segment, ray or line where at least two terms tie for the maximum, with all maximizing exponent pairs collinear. Use maximal such pieces. Along the line of equality of a given pair the inequalities against all other terms cut out an interval. A finite endpoint requires equality with a term whose restriction has a different slope, hence is a vertex. A vertical tie is already covered by the fixed-$j$ breakpoints. On every other edge the maximizing set is constant and its equation has the form
$$
 v=r u+h,\qquad r=p/q,\quad |p|\le d,\quad 1\le q\le l .
$$

**Moving to the nearest tie in one direction.** Fix a remaining point and a largest term with indices $(i_0,j_0)$. Among active terms choose one maximizing $D=|j-j_0|$, so $D\ge1$. Move vertically in the direction in which this term gains on the leader. By distance $R/D$ there is a tie for the maximum with the original leader, possibly already at distance zero. Take the first tie. It lies on a nonvertical edge. At the tie all terms active at the original point trail by at most $2R$, since each relative slope in the vertical direction is at most $D$ in absolute value.

In fact **every term within $2R$ of maximum at this tie has its exponent pair on the line**
$$
 \mathcal L:\quad i+rj=i_0+rj_0 .
$$
Along the edge its deficit relative to the leader is affine in $u$ with slope $(i_0-i)+r(j_0-j)$. A nonzero slope has absolute value at least $1/l$ by integrality. Moving in the direction of decreasing deficit would reach zero within horizontal distance $2lR$. The edge has to end by then since this deficit cannot become negative on it. This contradicts the vertex exclusions. Terms on $\mathcal L$ can have constant positive deficit along the entire edge, so we must allow terms that never maximize.

**Keeping the total degree small.** Cut the $u$ axis at the vertex coordinates and the fixed-$j$ breakpoints. On each open interval, as $v$ increases at a fixed $u$, the successive unique leaders have strictly increasing second indices
$$
 j_0'<j_1'<\dots<j_b'.
$$
The list of leading exponent pairs is fixed throughout the interval. Indeed the edges cannot end, change order or merge there, and the leader for each $j$ is fixed. Each jump corresponds to an edge, hence to a line in the exponent plane through the two leading pairs. Group consecutive jumps having the same exponent line into maximal runs. For each run extend its range of $j$ by **one jump** on either side when available. The sum of these extended widths is at most $3l$.

For the edge chosen above, all terms active at our original point have $j$ in the extended range of its run. To see this, at the tie choose one of the two extreme leaders there. If the $j$ of an active term lay beyond the extended range, the far leader of the first neighbouring jump outside the run would lie strictly between these two indices. This intervening leader is on the upper envelope as $v$ varies. Its weight at the tie is therefore at least the linear interpolation in $j$ of the weights of our two terms. Indeed this holds where it leads, and the difference is independent of $v$. So its deficit at the tie is at most $2R$. But its exponent pair is off $\mathcal L$, by the change of run, a contradiction. If there is no neighbouring jump in that direction the outermost leader already has the extreme $j$ of all terms.

**One polynomial per run.** Retain terms on $\mathcal L$ in the extended range. For $z=\exp(v-ru)$ their sum is
$$
 e^{(i_0+rj_0)u}\ F(z),\qquad F(Z)=\sum_{\rm retained}c_{ij} Z^j .
$$
The nonzero roots of this fixed polynomial number at most the extended width, after factoring out the lowest power. We claim some root $\xi$ satisfies $|\xi/z-1|<\varepsilon=X^{-C-10}$. Indeed
$$
 f(Z)=F(zZ)/(c_{i_0 j_0} z^{j_0})
$$
has coefficient 1 at $Z^{j_0}$ and $|f(1)|\le N e^{-R}$ by inactivity of the omitted terms. At some $|\zeta|=1$ one has $|f(\zeta)|\ge1$ by the coefficient bound on the unit circle. If all roots of $f$ were at distance at least $\varepsilon$ from 1, each linear factor would give an absolute ratio at 1 versus $\zeta$ of at least $\varepsilon/3$ by the triangle inequality. Thus $|f(1)|\ge(\varepsilon/3)^l>N e^{-R}$, a contradiction.

Two points associated to the same run and root have $\log z$ differing by at most $4\varepsilon$ for large $X$, by comparison to $\log|\xi|$. Multiplying the difference by $q$ gives
$$
 q(a_1-a_2)\log w+
 \big(q(b_1-b_2)-p(n_1-n_2)\big)\log|\delta|.
$$
The integer coefficients are bounded by $X^5$ by the initial sizes. Thus (4) forces the difference to vanish. All points associated to that root lie on **one exact line** $v=ru+h'$ in log coordinates. By the extended width bound this leaves at most $3l$ candidate lines on each interval.

## 4. Counting intersections without paying a full degree for every line

We need only $O(dl)$ additional cuts of the $u$ axis so that the real curve
$$
 P(e^u,e^v)=0
$$
between cuts consists of at most $l$ graphs, each strictly convex, strictly concave or affine. Here are the details.

Factor over $\mathbb R$, discarding multiplicities. A factor in $x$ alone contributes only cuts, and a factor $y$ can be discarded. For each remaining irreducible factor $F(x,y)$ of bidegree $(D,E)$ with $E\ge1$, cut at the logs of the positive zeros in $x$ of its leading and constant coefficients in $y$ and of $\operatorname{Res}_y(F,F_y)$. The resultant is nonzero by irreducibility in characteristic zero. The total number of cuts for this factor is $O(DE)$, with none needed if $D=0$. Indeed the determinant defining a resultant has degree in $x$ at most $E_1D_2+E_2D_1$ for bidegrees $(D_i,E_i)$. Positive roots are now simple and locally smooth, and ordered roots give graphs throughout each interval. No root can reach zero or escape to infinity at an interior point.

Set $B=xF_x$ and $C_1=yF_y$. Along a graph $dv/du=-B/C_1$. The second derivative has numerator
$$
 J=(C_1 x\partial_x-B y\partial_y)(-B)\,C_1
       + B(C_1 x\partial_x-B y\partial_y)(C_1)
$$
over $C_1^3$. Its bidegree is at most $(3D,3E)$. If $F\mid J$, all these graphs are affine. Otherwise cut at the logs of the positive zeros of $\operatorname{Res}_y(F,J)$, again costing $O(DE)$. The second derivative then has fixed nonzero sign on each graph. Since $\sum D\le d$ and $\sum E\le l$, this proves the stated cut count, including the factors in $x$ alone.

Refine by the cuts of Section 3. The cut points themselves cost $O(dl)$ indices since $u$ determines $n$. On each open interval every strictly convex or strictly concave graph meets each of the at most $3l$ lines in at most two points. Their total contribution is $O(dl^3)$.

**Affine graphs require arithmetic.** Any such graph gives $P(x,C x^{p/q})=0$ for all $x>0$, with $C>0$, $|p|\le d$, $1\le q\le l$. Indeed a sum of distinct real powers of $x$ cannot vanish on an open interval unless all coefficients vanish (differentiate in $\log x$ and use a Vandermonde determinant). Thus two exponents must coincide, giving the indicated rational slope, and the identity then holds everywhere. There are at most $l$ distinct such graphs globally, by evaluating at a positive $x$ where their values are distinct and the polynomial in $y$ is nonzero.

On one graph the number
$$
 W=w^{qa}|\delta|^{qb-pn}=C^q
$$
is fixed and $W\equiv\pm1\bmod G$ for every point. Also $W^2\ne1$ by the valuation above 7, since $a>0$. Take any one representative. Then $7^{2qa}(W^2-1)$ is a nonzero algebraic integer divisible by every such $G$. Its two absolute embeddings are at most $\exp(O((lL+d)X))$ by the sizes of $a,b,n$. As the $G$ are pairwise coprime, the product of their squares divides the absolute norm. Thus one graph contributes $O((lL+d)H)=O(dl)$ indices. All affine graphs together contribute $O(dl^2)$.

This proves the $O(dl^3\log X)$ bound in a box. Summing the $O(L^2H^6)$ boxes and using $d\ll LH$, $l\ll H$ proves (1). $\square$

## Scope and checks

The proof counts actual powers of the fixed input. The exception bound is absolute and can be much larger than the number of cases satisfying any sparsely specified extra hypotheses. It gives neither a relative frequency among simultaneous half-power passes nor a verdict on an individual prime. For the [application to the long-period question](long-ratio.md), the local orders need only divide a common exponent on part of the modulus.

**Comparison with general gcd estimates.** Taking the two polynomials $x-1,y-1$ gives the setting of [Corvaja and Zannier, Corollary 1](https://arxiv.org/pdf/math/0311030#page=2). The fixed positive fraction of the height in that estimate suffices for the earlier conclusion $r_n/n\to\infty$. The difficulty in (1) is that the height of the pair can be of order $LX$ while $\log G$ need only be of order $X/H$. A quantitative result for much more general polynomials and almost units, [Noubissie, Theorem 9, preprint](https://arxiv.org/pdf/2611.11341#page=7), bounds the number and degrees of exceptional hypersurfaces. Its displayed bound on their number grows exponentially in a power of the reciprocal height fraction. Here we use the specific two generators and pairwise coprime Pell moduli to obtain a polynomial bound in $L,H$ on the number of **indices** in one dyadic interval. No claim of priority is intended.

[ReturnDeterminant.lean](ReturnDeterminant.lean) checks the divisibility of the determinant over a commutative ring, identities and inequalities for the omitted weights, the final log comparison, the area separation inequality, the bounds along an edge and exponent accounting. The construction of the boxes, bounds on algebraic numbers, use of Matveev's theorem and the real curve argument are written proofs. The companion note gives finite checks separately.
