# An interior square for the product of the neighbours

January 1, 2027 · [The equivalence and exact checks](extra-solutions.md) · [Restrictions on Pell formulas](sparse-gaussian.md)

Write $\theta=\sqrt2$, $\alpha=1+\theta$, $\alpha^k=a+h\theta=A$ with odd $k\ge7$. Put
$$
 W=2ah=P_{2k},\qquad S=a^2+2h^2=4h^2-1,\qquad D=P_{2k-1}P_{2k+1}.
$$
We have $a^2-2h^2=-1$, $S^2-2W^2=1$ and
$$
 D=W^2+1=(S^2+1)/2=a^4+4h^4 .
$$
Thus there are two standard representations of $D$ by two squares. Up to signs and interchange they are $(1,W)$ and $(a^2,2h^2)$. The [Gaussian argument](extra-solutions.md#the-two-integer-version) identifies the desired extra solution at either prime index with a third representation.

## Exact interval

There is a third representation if and only if
$$
 \boxed{1+t(2W-t)\ \text{is a square for some integer}\quad 0<t<W-2h^2.} \tag{1}
$$
Indeed write $D=X^2+Y^2$, $0\le X\le Y$. Then $2h^2\le Y\le W$, by rounding $\sqrt{D/2}$ up and $\sqrt D$ down. The endpoints give exactly the standard pairs. Set $t=W-Y$. Conversely any such square gives $X$ and $Y=W-t$.

For a third representation define a second positive integer $r$ by $X+Y=S-2r$. The sum is odd because $D$ is odd. Its maximum $S$ occurs exactly for the consecutive pair. With $Z=Y-X>0$,
$$
 X^2=1+2tW-t^2,\qquad Z^2=1+4rS-4r^2. \tag{2}
$$
In particular $X^2\ge 2W$ and $Z^2\ge4S-3$ already by integrality. The parameters $t,r$ measure the change in the large coordinate from one endpoint and in the sum of the coordinates from the other.

## Bounds at both endpoints

**Theorem.** Every third representation satisfies the effective bounds
$$
 t\gg\frac{\sqrt k}{(\log(2k))^{7/2}},\qquad
 r\gg\frac{k}{(\log(2k))^3}. \tag{3}
$$
More precisely write $m=dv^2$ with $d$ squarefree, for $m=t$ or $r$. Put
$$
 H_t(d)=d\log^3(2d),\qquad H_r(d)=\sqrt d\log(2d).
$$
Then with absolute effective constants,
$$
 k\ll H_m(d)\big(H_m(d)+\log(2m)\big)\log(2k). \tag{4}
$$
For any fixed finite set of squarefree parts, a stronger, ineffective bound holds for every $\eta>0$ and all sufficiently large $k$,
$$
 \boxed{m>\alpha^{(2/5-\eta)k}.} \tag{5}
$$
These restrictions do not use primality. The constants in (3) and (4) have not been optimized for computation. None of the bounds guarantees an interior square.

### Two small norms

Throughout, $A=\alpha^k$, so $a=(A-A^{-1})/2$, $h=(A+A^{-1})/(2\theta)$, $S=(A^2+A^{-2})/2$ and $W=(A^2-A^{-2})/(2\theta)$.

**Near the axis.** Put $b=i\theta$, $s=\sqrt{t/\theta}>0$ and $\gamma=s(1-i)$, so $\gamma^2=-tb$. The field $L=\mathbb Q(b,\gamma)$ depends only on the squarefree part $d$ of $t$. It is a totally imaginary quartic field since $-db$ has nonsquare norm $2d^2$ in $\mathbb Q(b)$. Its discriminant has magnitude at most $8^2\cdot32d^2$, by the relative order with basis $1,\gamma/v$ over $\mathbb Z[b]$ and the discriminant tower formula. The algebraic integer
$$
 U=X+\gamma(a+bh)=X+s(A+iA^{-1})
$$
has relative norm $1-t^2-tb$, since $(a+bh)^2=-1+bW$. Therefore $|N_{L/\mathbb Q}U|=t^4+1$. We have
$$
 0<1-\frac{U\bar U}{4s^2 A^2}\ll t A^{-2}. \tag{6}
$$
In fact $s^2A^2-X^2=t^2-1+s^2A^{-2}>0$, and
$4s^2 A^2-U\bar U=2sA(sA-X)+t^2-1$. Here $\bar U$ means complex conjugation in the chosen embedding. It need not be the relative conjugate in $L$.

**Near the diagonal.** Put $s=\sqrt{2r}$ and $U=Z+4\sqrt r\,h=Z+s(A+A^{-1})$. For $d>1$ the field $L=\mathbb Q(\sqrt d)$ has discriminant of magnitude at most $4d$. The algebraic integer $U$ has norm $1-4r-4r^2$. Moreover
$$
 0<\left|\frac{U}{2sA}-1\right|\ll r A^{-2}. \tag{7}
$$
Indeed $Z^2-s^2(A-A^{-1})^2=1+4r-4r^2\ne0$. Divide by the sum of the positive square roots and by $2sA$. When $d=1$, $Z^2$ differs from the integer square $(4\sqrt r\,h)^2$ by $4r^2+4r-1$. The gap between consecutive squares gives $r\gg A^{2/3}$, which suffices for (4) and (5). For $d=2$ write $r=2v^2$. Then $Z^2-(4va)^2=1+4r-4r^2$, so the same stronger bound holds.

### Proof of the effective bounds

We can assume $m\le A^{1/2}$, since otherwise (4) is immediate, and use the indicated field of unit rank 1. We use Bérczes, Evertse and Győry, [Lemma 3.5](https://arxiv.org/pdf/1301.7168#page=9) and [Proposition 3.10](https://arxiv.org/pdf/1301.7168#page=12). The regulator $R_L$ satisfies
$$
 1\ll R_L\ll\sqrt{|\Delta_L|}\log^{[L:\mathbb Q]-1}(2|\Delta_L|)
 \ll H_m(d).
$$
Choose a unit $\epsilon$ generating the free part with $|\epsilon|>1$ at the chosen place. By the definition of regulator in rank 1, $\log|\epsilon|$ is $R_L$ or $R_L/2$. Write $U=\epsilon^j U_0$ with $1\le |U_0|<|\epsilon|$. The size estimates just obtained give $|j|\ll k$. There are two archimedean places. At the other one the absolute value of $U_0$ is bounded by $|N U|$, since $U_0$ is integral and the first magnitude is at least 1. Thus the absolute logarithmic heights of $\epsilon$ and $U_0$ are $O(R_L)$ and $O(R_L+\log(2m))$, respectively.

For (6) take the three bases and corresponding exponents
$$
 (\alpha,\epsilon\bar\epsilon,U_0\bar U_0/(4s^2)),\qquad(-2k,j,1).
$$
For (7) take
$$
 (\alpha,\epsilon,U_0/(2s)),\qquad(-k,j,1).
$$
They all lie in a field of bounded absolute degree, adjoining the complex conjugate field and $\theta$ if necessary. In the second case $s=\sqrt{2r}$ already lies in $L(\theta)$. The heights of the third bases are $O(R_L+\log(2m))$. In both cases the product of the powers less 1 is nonzero, and its magnitude is $\ll A^{-3/2}$. Proposition 3.10 at the chosen infinite place bounds the negative logarithm of this magnitude above by
$$
 O\big((1+R_L)(1+R_L+\log(2m))\log(2k)\big).
$$
This proves (4). To see (3) we may assume $m\le k$, substitute $d\le m$ in (4) and collect logarithms. $\square$

### Proof for fixed squarefree parts

Fix $d$. Write $Y_0=X$ for $m=t$, and $Y_0=Z$ for $m=r$. Put $c=\sqrt{d/\theta}$ in the first case and $c=\sqrt{2d}$ in the second. In both cases (2) gives
$$
 |Y_0-cvA|\ll_d v^3/A .
$$
Assume $m\le A^{2/5-\eta}$ along an infinite sequence, with $0<\eta<2/5$. At the integer vector $(Y_0,va,vh)$ take the three independent linear forms
$$
 x-c(y+\theta z),\qquad y-\theta z,\qquad z.
$$
The absolute product is $\ll_d (v^3/A)(v/A)(vA)=v^5 O_d(A^{-1})\ll_d A^{-5\eta/2}$. The vector has sup norm $O_d(vA)\ll_d A^{6/5}$ and tends to infinity. By [Schmidt's Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio17-7.pdf), a nonzero rational linear relation holds on an infinite subsequence. Dividing by $vA$ and passing to the limit gives a rational relation between $c,1/2,1/(2\theta)$. The latter two are independent, so $c\in\mathbb Q(\theta)$.

For $m=t$ this is impossible since the conjugate of $c^2=d/\theta$ is negative. For $m=r$ we can have $\sqrt{2d}\in\mathbb Q(\theta)$ only for $d=1,2$, already handled by the consecutive-square gaps. This proves (5) for each $d$ and hence for any fixed finite collection. $\square$

In particular a construction that searches a fixed distance from either standard pair cannot suffice at arbitrarily large indices. An extra point, if it exists, must come from the interior. The range in (1) is still exponential in $k$.
