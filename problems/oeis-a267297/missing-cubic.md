# The cubic test for the missing factor

December 29, 2026 · [Main result, notation and checks](missing-factor.md) · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2)

Assume $n=2k\pm1$ is either index of a genuine pair and $Q=P_n$. We use $w=(3+\theta)/(3-\theta)$, $\delta=(1+\theta)/(1-\theta)$, $\theta^2=2$. For a prime $z\mid Q$ put $\sigma=(2/z)$ and $S=z-\sigma$. Then $z>7$ by $2n\mid S$ and $z\equiv1\bmod4$ since $A_n^2\equiv-1\bmod z$. Also $Q\equiv1\bmod7$ since $\alpha^6\equiv1\bmod7$ and $n\equiv\pm1\bmod6$. We call $z$ eligible here if $3\mid S$.

**Theorem 2.** For every eligible prime factor there is a representation
$$
 x^2+6y^2=cz,\qquad c=\begin{cases}1&\sigma=1,\\2&\sigma=-1.\end{cases}
$$
It is unique up to the two signs, and
$$
 \boxed{\quad 3\mid y,\qquad w^{S/3}=1\bmod z\ \Longleftrightarrow\ 7\mid xy .\quad} \tag{4}
$$
No half power is needed for (4).

Assume (H) and let $M=e/T$, $d=ne/3$, $F=w^d$ as in the main note. The following statements hold even when $Q$ is not squarefree.

1. If $3\mid M$, then every integer solution of $X^2+6Y^2=Q^2$ has $21\mid Y$. The converse holds if $9\nmid S$ at every prime divisor.
2. If $F$ is primitive of order 3 at **every** prime divisor and the ratio is 1, set $a=e/s=(T/s)M$. A representation of $c_Q Q$, oriented by the signed return at $s/3$, satisfies
$$
 Y\equiv 9[\epsilon n a]_3 X\pmod{21},\qquad
 c_Q=\begin{cases}1&\epsilon=1,\\2&\epsilon=-1,\end{cases} \tag{5}
$$
where $[v]_3$ is the representative $1$ or $-1$ of the nonzero class modulo 3. In particular the sign depends on the missing factor modulo 3 and on whether $T=s$ or $2s$.

## The two signed cubic characters

The proof specializes classical cubic reciprocity. We use the cubic Jacobi symbol and formulas (2.1)–(2.6) in [Zhi-Hong Sun, *Cubic congruences and binary quadratic forms*, pp. 4–5](https://arxiv.org/pdf/2503.12861#page=4). We include the sign calculation because the identity of a cube root matters in (5).

First take **any** prime $z>7$ congruent to 1 modulo 4 with $3\mid S$. By quadratic reciprocity $(-6/z)=(2/z)(-3/z)=1$. For a square root $r_0$ of $-6$ modulo $z$, the lattice $x\equiv r_0y\bmod z$ has determinant $z$. The ellipse $x^2+6y^2<13z/4$ has area $13\pi z/(4\sqrt6)>4z$. By Minkowski's convex body theorem a nonzero lattice point gives norm $z,2z$ or $3z$. At $3z$, replace $(x,y)$ by $(2y,x/3)$ to get norm $2z$. Reduction modulo 3 fixes $c$ as stated. We have $\gcd(x,y)=1$, $3\nmid x$, $x+y$ odd and $7\nmid(x+y)(x-y)$. Neither coordinate vanishes modulo $z$. Two representations agree up to signs since, after choosing the same root modulo $z$, their determinant is divisible by $z$ and bounded by $cz/\sqrt6<z$ in absolute value.

Define
$$
 t=y/x\bmod3,\qquad
 4^b=4^t\left(\frac{x+y}{x-y}\right)^2\bmod7,\qquad
 \omega_z=\frac{(3y/x)\theta-1}{2}\pmod z .
$$
Here $b$ is unique modulo 3 since 4 generates the subgroup of squares modulo 7. The exponents on $\omega_z$ below are read modulo 3. We claim
$$
 \boxed{\delta^{S/3}=\omega_z^{\sigma t},\qquad
             w^{S/3}=\omega_z^{\sigma b}.} \tag{6}
$$
For a divisor of $P_n$, $\delta$ has order $n$ dividing $S/3$ as $n>3$ is prime. Thus $t=0$. The remaining square in the formula for $4^b$ equals 1 precisely when $4xy\equiv0\bmod7$. This proves (4) from (6).

### From the norm-one group to Eisenstein integers

Write $\omega=(-1+\sqrt{-3})/2$, $\ell=1+2\omega$ and $(u/v)_3$ for the cubic Jacobi symbol in $\mathbb Z[\omega]$. Modulo $z$, identify $\ell=(3y/x)\theta$, so $\omega$ maps to $\omega_z$. For $m=1,3$ set
$$
 \pi_m=x-my\ell,\qquad 3y(m+\theta)=\ell\pi_m\bmod z .
$$
The cubic symbols of rational units in the numerator over rational denominator $z$ are 1. The same holds for $\ell$ since its square is rational. Write $(\pi_m/z)_3=\omega^j$. If $z\equiv1\bmod3$, its two conjugate prime factors give the quotient of the two conjugate values of $m+\theta$ to exponent $(z-1)/3$. In detail, reducing at the first prime, the symbol at the second becomes the inverse of the symbol of $m-\theta$ at the first. Conjugation gives the other component. If $z\equiv-1\bmod3$, the symbol is given by the exponent $(z^2-1)/3$, and the $(z-1)$st power of $m+\theta$ equals $(m-\theta)/(m+\theta)$. Hence in both cases
$$
 \left(\frac{m+\theta}{m-\theta}\right)^{S/3}=\omega_z^{\sigma j}.
$$

### The input of norm 7

We may negate both $x,y$ so that $x\equiv-1\bmod3$. For $\pi=\pi_3=x-3y-6y\omega$ the norm is $cz+21y^2$. Thus
$$
 (\pi/z)_3=(z/\pi)_3=(-21y^2/c\,/\,\pi)_3 .
$$
Here and below division in a numerator is by a unit modulo the denominator. The norm shows coprimality with $z$ and $7$, and $\pi$ is prime to $2,3,y$. For a denominator $u+v\omega$ congruent to $-1\bmod3$, Sun's (2.1) gives
$$
 \left(\frac{3}{u+v\omega}\right)_3
 =\left(\frac{\ell}{u+v\omega}\right)_3^2=\omega^{2v/3}.
$$
We used $3=-\ell^2$ and that $-1$ is a cube. Thus $(3/\pi)_3=\omega^{-4y}=\omega^t$. The factor 2 contributes 1 by reciprocity since $\pi\equiv1\bmod2$. The part of $y$ prime to 3 contributes 1 since $\pi$ reduces to the integer $x$ there. If $3\mid y$ its 3-part also contributes 1 because $t=0$.

Finally $(7/\pi)_3=(\pi/7)_3$. At the two factors of 7, $\ell$ reduces to $2,-2$, so $\omega$ reduces to $4,2$ and $\pi$ to $x+y,x-y$. Evaluating the product at the first factor gives $((x+y)/(x-y))^2$ in $\mathbb F_7$. This proves the formula for $b$.

### The Pell unit

Now $\pi=\pi_1=x-y\ell$ has norm $cz-3y^2$. If $3\mid y$ take $x\equiv-1\bmod3$ as before. Reciprocity gives $(\pi/z)_3=(3y^2/c\,/\,\pi)_3$. As above the factors away from 3 contribute 1. For $3\parallel y$ the power of 3 in $3y^2$ is a cube. For $9\mid y$ the supplement gives $(3/\pi)_3=1$.

Otherwise we may choose $x\equiv-1$ and $y\equiv1\bmod3$. Changing either sign alone inverts both the predicted symbol and the actual one by conjugation up to sign. Here $t=-1$ and $\pi'=\omega\pi=2y+(x+y)\omega$ is congruent to $-1\bmod3$. Put $J(m)=(m^2-1)/3\bmod3$ for $3\nmid m$. This is additive under multiplication and $(\omega/m)_3=\omega^{J(m)}$ by the definition of the symbol and multiplicativity. Reciprocity gives
$$
 (\pi/z)_3=(\omega/z)_3^{-1}(3y^2/c\,/\,\pi')_3
 =\omega^{-J(z)+2(x+y)/3+2J(y)-J(c)} .
$$
Indeed $\pi'\equiv x\omega\bmod y$ and $\pi'\equiv\omega\bmod2$. Squaring $cz=x^2+6y^2$ gives $J(c)+J(z)=2J(x)+1\bmod3$. Writing $x=-1+3i$, $y=1+3j$ now reduces the exponent to $4i-1+2(i+j)+4j=-1\bmod3$. This completes (6).

## How to use composite moduli

Suppose (H) holds. The order of $w$ at $z\mid Q$ divides $3d$, with $3\nmid d$. At primes with $3\nmid S$ the order is prime to 3, so $F=1$. At $3\parallel S$ the order is prime to 3 exactly when $w^{S/3}=1$. At $9\mid S$ we must have $w^{S/3}=1$ since the order divides both $3d$ and $S$, but this allows either value of the 3-part of the order. These conclusions at $z$ determine the alternatives at $z^f$ under (H).

We give the composition details for two uses below. Let $b>1$ have only eligible prime factors of $Q$, with unrestricted multiplicities, and let $r_0^2\equiv-6\bmod b$. Write $c_b=1$ if $(2/b)=1$, otherwise $c_b=2$. There is a primitive representation
$$
 X^2+6Y^2=c_b b,\qquad X\equiv r_0 Y\bmod b,
$$
unique up to global sign. For each $z^f\parallel b$, choose the signs in $x_z^2+6y_z^2=c_z z$ to match $x_z/y_z=r_0\bmod z$. Multiply the elements $(x_z+y_z\sqrt{-6})^f$ and divide by $2^{\lfloor m/2\rfloor}$, where $m$ counts the factors with $c_z=2$ with multiplicity. This is integral because both scalar coefficients in each such pair are even. The norm is $c_b b$. Evaluating each power at $\sqrt{-6}=-r_0$ gives zero modulo the corresponding $z^f$. At $+r_0$ it gives a unit at $z$, and the other prime factors give units there as well. Thus the representation is primitive at the odd primes. It is also primitive at 2 by the norm. The determinant bound used above proves uniqueness. Every primitive representation arises in this way by taking $r_0=X/Y\bmod b$.

In particular $3\mid Y$. The function
$$
 \chi(X,Y)=\left(\frac{X+Y}{X-Y}\right)^2\bmod7
$$
multiplies under this composition. It evaluates $\sqrt{-6}$ at $1,-1$ modulo 7, takes a ratio and squares. Rational factors cancel.

### A test using all representations

If $3\mid M$, then $F=1$ at every prime and $w^{S/3}=1$ at every eligible prime. Thus each $\chi(x_z,y_z)=1$. Given $X^2+6Y^2=Q^2$, divide out $\gcd(X,Y)$ to leave a primitive solution with norm $b=(Q/\gcd(X,Y))^2$. For $b=1$ the second coordinate vanishes. Otherwise all its prime factors are eligible since the primitive representation gives a square root of $-6$. The composition just proved gives $3\mid Y$ and $\chi(X,Y)=1$. Hence $7\mid XY$, and $7\nmid X$ since $-1$ is a nonsquare modulo 7 and $Q^2\not\equiv0\bmod7$. This proves $21\mid Y$.

Conversely, if $7\mid Y$ for every representation, apply this to the integral element
$$
 \frac Qz \frac{(x_z+y_z\sqrt{-6})^2}{c_z}
$$
of norm $Q^2$ for each eligible prime. Thus $7\mid x_z y_z$ at all these primes. If $9\nmid S$ everywhere, the local rules imply $A=Q$ and $3\mid M$. For **prime** $Q$ this simplifies further. We have $3\parallel S$, $Q\equiv1\bmod7$ and $c_Q$ is a square modulo 7, so $7\nmid x_Q$. Hence
$$
 3\mid M\quad\Longleftrightarrow\quad c_Q Q=x^2+2646\,u^2
 \quad\text{for some integers }x,u.
$$

### A signed prediction at a third of a return

First let $b>1$ be any divisor of $B$ and write $F^j=u+v\theta\bmod b$ for $3\nmid j$. We have $2u=-1$, $8v^2=-3$, so $r_0=-4v$ is a square root of $-6\bmod b$. In the representation oriented by $r_0$ we have
$$
 F^j=\frac{(3Y/X)\theta-1}{2}\bmod b,\qquad
 \boxed{\chi(X,Y)=4^{\,j\,((2/b)b-1)/(3d)}\bmod7.} \tag{7}
$$
The exponent means first dividing the numerator by 3 in the integers, then dividing by $d$ modulo 3. Here $(2/b)$ is a Jacobi symbol.

To see (7), choose the local signs as in the composition. If $\chi(x_z,y_z)=4^{b_z}$, then $w^{S/3}=(F^j)^{\sigma b_z}$ by (6). Raise to $d$ and compare with $F^{S/3}$ to get $b_z=j\sigma(S/3)/d\bmod3$ since $j^{-1}=j\bmod3$. Now
$$
 (2/b)b=\prod_{z^f\parallel b}(1+\sigma S)^f
 \equiv1+\sum_{z^f\parallel b}f\sigma S\bmod9 .
$$
Multiplicativity proves the formula even when some $9\mid S$.

With $B=Q$, (7) gives $\chi=4^{2\epsilon j}$ because $\epsilon Q-1=6\epsilon d$. We know $X^2-Y^2\equiv c_Q\bmod7$, $7\nmid X$ and $3\mid Y$. The possible slopes $Y/X\bmod7$ are $0,2,-2$, giving $\chi=1,2,4$ respectively. Thus $Y\equiv9[\epsilon j]_3 X\bmod21$. In the proof of [Theorem 1](missing-factor.md#a-bound-using-three-powers), $G^{na}=F$ and $G^3=1$. Taking $j=na$ gives $F^j=G$, proving (5). This last orientation uses the smaller ratio. The character of $F$ alone is already forced by (H).

If both indices have $B=Q$ and ratio 1, their two oriented forms satisfy a joint congruence. Since $p\equiv-1$, $q\equiv1\bmod3$ and $\epsilon_p=-\epsilon_q$,
$$
 a_qY_pX_q\equiv a_pY_qX_p\pmod{21}.
$$
Equivalently one can first replace each $a_i$ by its sign modulo 3. This prediction still allows either sign for each missing factor. We have no contradiction from it.

### Checks on the signs and on the converse

At the following two prime Pell numbers the signs of $w^{ns}$ differ. The orientation is taken from $G$ at $t=s/3$ using $3h\equiv j_{\rm pred}/a\bmod n$, where $j_{\rm pred}$ is the [predicted exponent](norm-seven.md#the-prediction).

| $n$ | $s$ | $w^{ns}$ | $M$ | $a=e/s$ | $(X,Y)$ | $Y/X\bmod21$ |
|---:|---:|---:|---:|---:|---:|---:|
| 29 | 30,731,367 | $+1$ | 25 | 25 | $(150698,105207)$ | 9 |
| 41 | 5,325,792,744,111 | $-1$ | 2 | 4 | $(10203035,16546692)$ | $-9$ |

The distinction at $9\mid S$ occurs for the actual input. Both of the following primes divide the indicated $P_n$, pass (H) locally and have $7\mid xy$. The last column gives the two coefficients of $F$ modulo that prime.

| $n$ | $z$ | $(x,\lvert y\rvert)$ | $F$ |
|---:|---:|---:|---:|
| 3,389 | 18,727,613 | $(5126,1365)$ | $(1,0)$ |
| 6,199 | 111,581 | $(94,189)$ | $(55790,55200)$ |

The second example shows why $7\mid xy$ alone does not put a factor in $A$. At $n=271$, $z=78049$ has $S=78048$ divisible by 9 and $(x,|y|)=(125,102)$ with $7\nmid xy$. This rules out (H) there using only the representation and $3\parallel e$.

[Computations, verification scope and replay](missing-factor.md#computations)
