# A coefficient formula at every power of the Pell index

January 1, 2027 · [Consequences for the existence problem](correlation-tests.md) · [Jacobi products and notation](norm-fibers.md)

The first derivative test at $n$ can lose the entire contribution of a prime $z\mid P_n$ with $n^2\mid z-(2/z)$. We compute the full character of $\delta$ at level $R=n^j$ using one weighted sum of coefficients. For the ordinary case this leaves only a reduction modulo 7 to test the second direction. The proof below derives the formula on the required support by finite field and polynomial calculations.

## Statement

Let $n$ be a prime index of a genuine pair, $Q=P_n$, $\epsilon=(2/n)$, $e=(Q-\epsilon)/(2n)$, $\theta^2=2$, $\delta=-3-2\theta$. Assume $n\nmid e$. Use $F_R,K_R,\sigma_b$ from the [joint setup](norm-fibers.md#setup-and-result) with $R=n^j$, $j\ge1$, $\zeta=\zeta_R$. Write $\chi_{\delta,R}$ for the $R$th power character in $F_R$ applied to ideals extended from $K_R$. Put $s=R/n$.

For $\rho\in K_R^\times$ supported above $Q$, choose $f\in\mathbb Z_{(n)}[\theta][T]$ with $f(\zeta)=\rho$. Here rational denominators prime to $n$ are allowed. Such lifts exist by the coprime discriminants of $\mathbb Q(\theta)$ and $\mathbb Q(\zeta)$. Define
$$
 \mathcal D_R(\rho)=
 -\frac{\theta}{s}\operatorname{Tr}_{F_R/\mathbb Q(\theta)}
             \left(\frac{\zeta f'(\zeta)}{f(\zeta)}\right)\pmod R .
$$

**Theorem 2.** The expression is well defined, belongs to $s\mathbb Z/R\mathbb Z$, and
$$
 \boxed{\chi_{\delta,R}((\rho))=\zeta_R^{-8\epsilon e\,\mathcal D_R(\rho)}.} \tag{1}
$$
For $\rho\bar\rho=Q^2$ and $f=\sum_{i=0}^{R-1}(a_i+\theta b_i)T^i$, take the coefficients $c_i$ of $Tf'(T)f(T^{-1})$ modulo $T^R-1$. Then
$$
 \boxed{\mathcal D_R(\rho)=-\theta Q^{-2}
     \left(n c_0-\sum_{a=0}^{n-1} c_{as}\right)\bmod R .} \tag{2}
$$
In particular there is no division by a nonunit in (2). At $R=n$ this is the negative of the [normalized first derivative](ray-obstruction.md#when-the-auxiliary-prime-is-the-pell-index).

**Well-definedness.** The trace of $\zeta^i$ is $R\,\mathbf1_{R\mid i}-s\,\mathbf1_{s\mid i}$. The trace of an $n$-integral element is therefore divisible by $s$. This proves integrality and (2). Changing $f$ by $\Phi_R g$ changes the logarithmic derivative inside the trace by
$$
 \frac{R}{\zeta^s-1}\frac{g(\zeta)}{f(\zeta)} .
$$
The trace of the last fraction $g/f$ down to $F_n$ is divisible by $s$ by tracing powers of $\zeta$ over $\zeta^s$. The trace to $\mathbb Q(\theta)$ of an $n$-integral element of $F_n$ divided by $\zeta_n-1$ remains $n$-integral. Indeed pair inverse roots for the trace of $1/(\zeta_n-1)$, then use the geometric series for $(\zeta_n^i-1)/(\zeta_n-1)$. The change in $\mathcal D_R$ thus vanishes modulo $R$.

The function is additive on products. Substitution $T\mapsto T^b$ gives $\mathcal D_R(\sigma_b\rho)=b\mathcal D_R(\rho)$. Substitution of $T^{-1}$ and conjugation of $\theta$ together fix $\rho$, so the answer is rational modulo $R$. For $r\mid R$ a power of $n$ greater than 1, substitution of $T^{R/r}$ gives
$$
 \mathcal D_R(\rho)=(R/r)\mathcal D_r(\rho)\quad(\rho\in K_r). \tag{3}
$$
These arguments hold for any element that is a unit over $n$.

## Step 1. Lift the smaller Jacobi product to an array

First take a prime $z\mid Q$ with $R\mid S_z=z-\sigma$, $\sigma=(2/z)$. Use the prime and roots of [the smaller Jacobi product](norm-fibers.md#the-smaller-integral-jacobi-product). Write $Z=z^d$ with $d=1$ or 2 and $\eta=\xi^R$, so $\eta+\eta^{-1}=\theta$. At that prime, write $\delta=\zeta_n^t$ in the residue field. Let $u=S_z/R$.

We shall prove the two evaluations
$$
 \begin{aligned}
 \mathcal D_R(A_{z,R})&=-s\epsilon\sigma u t/2\bmod R,\\
 \chi_{\delta,R}((A_{z,R}))&=\zeta_R^{s W_n\sigma u t}.
 \end{aligned} \tag{4}
$$
The second follows already from the [ideal exponents](norm-fibers.md#the-smaller-integral-jacobi-product). At the chosen prime in $K_R$ the symbol of $\delta$ is $\zeta_n^{2\sigma u t}$. In the split quadratic case there are two equal factors. In the inert case the extra factor in $(Z-1)/R$ is $z-1\equiv-2\bmod n$. The weight $W_R/2$ reduces to $W_n/2$.

For the first evaluation, decompose the character of order $8R$ over $\mathbb F_Z$ as
$$
 \psi(x)=\chi(x)\zeta_R^{L(x)},\qquad \chi(x)\in\mu_8,\quad L(x)\in\mathbb Z/R\mathbb Z
 \quad(x\ne0).
$$
Use the cyclic polynomial $J(T)=\sum_{x\ne0}\chi(x)\phi(1-x)T^{L(x)}$ with $T^R=1$, $\phi$ the quadratic character. Take $A(T)=J(T)$ for $d=2$. For $d=1$ multiply $J(T)$ by the same sum with $\chi$ replaced by $\chi^{-1}$, leaving $T$ unchanged. This is the other representative of $H/\langle z,h\rangle$ in the earlier construction.

The coefficients of $A$ lie in $\mathbb Z[\theta]$, with $A(T^{-1})$ obtained by negating $\theta$. To see this, each $g_a$ in $H$ acts on the coefficients by $\eta\mapsto\eta^a$ and on $T$ by $T\mapsto T^a$. The Frobenius and inversion substitutions proving invariance for the Jacobi product work unchanged as identities of cyclic polynomials. Thus the element $a\equiv-1\bmod8$, $a\equiv1\bmod R$ fixes the coefficients, and $h$ negates $\theta$ and inverts $T$. At every $R$th root, including 1, the character still has order divisible by 8 and its product with $\phi$ is nontrivial. The Jacobi norm therefore gives $A(T)A(T^{-1})=z^2$ in the group ring. Choose a sign so that $f(T)=\pm A(T)/z$ has $f(1)=1$.

## Step 2. Compute the first moment by a finite field sum

Write $M(f)=-\theta f'(1)/f(1)\bmod R$, independent of the representative modulo $T^R-1$. We claim
$$
 M(f)=s\,\epsilon^j\sigma u t/2\bmod R . \tag{5}
$$

For clarity, take logarithmic derivatives at $T=1$ with coefficients reduced modulo $R$ in the cyclotomic integers containing $\eta$ and a nontrivial additive character $\Psi$ of $\mathbb F_Z$. This means the derivative divided by the value, with no analytic logarithms. The relevant Gauss sums are units since $n\nmid Z$. For any nontrivial character $\lambda$ of order 8 put
$$
 g(\lambda)=\frac{\sum_{x\ne0}\lambda(x)L(x)\Psi(x)}
                  {\sum_{x\ne0}\lambda(x)\Psi(x)} .
$$
The Jacobi–Gauss identity for $\chi(x)T^{L(x)}$ and $\phi$ gives $J'(1)/J(1)=g(\chi)-g(\chi^5)$. Indeed grouping by the sum of the two arguments proves the identity at every $R$th root, hence modulo $T^R-1$.

For two such characters $\lambda,\mu$, additive orthogonality gives
$$
 g(\lambda)-g(\mu)=Z^{-1}
       \sum_{x\ne0,1}(\lambda(x)-\mu(x))L(1-x). \tag{6}
$$
To check this, multiply each numerator by the conjugate Gauss sum and divide by $Z$. With the ratio of the arguments denoted $x$, the inner sum is
$\sum_{y\ne0}(L(x)+L(y))\Psi((x-1)y)$.
At $x=1$ it cancels in the difference. At $x\ne1$ this is $-L(x)+C+L(x-1)$ by changing variables, for a constant $C$. The constant cancels. So does the term with $L(x)$, since on each fiber of an order-eight character $L$ ranges uniformly modulo $R$ and $R$ is odd. Also $L(-1)=0$.

Now $Z\equiv1\bmod R$. Group the sum in (6) by $x^{(Z-1)/8}=\eta^a$ in the residue field. On that class $\chi(x)=\eta^{Ra}$ since $R^{-1}\equiv R\bmod8$, and the product of $1-x$ there is $1-\eta^a$. Only odd $a$ contribute for $\lambda=\chi,\mu=\chi^5$. Pairing $a$ and $-a$ and using $L(\eta)=0$ gives
$$
 J'(1)/J(1)=2\theta\epsilon^j\big(L(1-\eta)-L(1+\eta)\big)
           =-\theta\epsilon^j L(\delta),
$$
since $((1+\eta)/(1-\eta))^2=\delta$. The same derivative results for $\chi^{-1}$. Finally $\zeta_R^{8L(\delta)}=\delta^{(Z-1)/R}$ in the residue field by the definition of $\psi$. Thus $8L(\delta)=s\,d\sigma u t\bmod R$. Multiplication by $-\theta$ and by the $2/d$ factors proves (5).

## Step 3. Pass from the moment to the primitive trace

For a polynomial $v$ over $\mathbb Z_{(n)}[\theta]$ let
$$
 \mathcal N v(X^n)=\prod_{\omega^n=1}v(\omega X),\qquad
 \mathcal T v=\varphi^{-1}\mathcal N v,\qquad
 \varphi(\theta)=\epsilon\theta .
$$
The product is a polynomial in $X^n$ over the same coefficient ring by symmetry. Use any polynomial representative of the cyclic $f$ from Step 1. We need
$$
 \mathcal T f=f\bmod X^{R/n}-1 . \tag{7}
$$

At 1 this follows by pairing inverse roots. At a root of order $n^{i-1}$ for $2\le i\le j$, the left side before applying $\varphi^{-1}$ is the norm from level $n^i$. On the right, extend $\varphi$ to the eighth roots by $\eta\mapsto\eta^n$. Applying it to the coefficients and substituting the $n$th power of a primitive $n^i$th root replaces the character at level $n^i$ by its $n$th power. It therefore uses the same prime of the cyclotomic field restricted to level $n^{i-1}$. Explicitly, if the first character reduces to $x^{(Z-1)/(8n^i)}$ at a chosen prime, its $n$th power reduces to $x^{(Z-1)/(8n^{i-1})}$ at the prime below. A prime for the first character exists by matching a generator of $\mathbb F_Z^\times$ to the corresponding primitive root. Conjugating all data gives the other choices.

By [the valuation formula (1)](norm-fibers.md#the-smaller-integral-jacobi-product), summing the exponents at level $n^i$ over the lifts of an index $b$ at level $n^{i-1}$ gives
$$
 E_{n^{i-1}}(b)+n-1 .
$$
Indeed each unit below has $(n-1)/2$ complete lifts in the lower half, plus one if it was in the lower half itself. Each fiber of $\lambda$ has four elements and the counts are divided by two. The extra constant cancels on normalizing by $z$ at both levels. This proves equality of the two fractional ideals in (7) at the specified root. All conjugate absolute values are 1, so their quotient is a root of unity by Kronecker's theorem. The only such roots in $K_{n^{i-1}}$ are $\pm1$. Indeed the roots in $\mathbb Q(\zeta_{8n^{i-1}})$ are the powers of $\zeta_{8n^{i-1}}$, and the kernel fixing $K_{n^{i-1}}$ fixes just $\pm1$ among them. Finally $\mathcal T f\equiv f\bmod n$ as polynomials, by reduction of the norm and Frobenius. The two evaluations are units above $n$, so the sign is positive. This proves (7).

We include the precision argument. If $v\equiv v'\bmod n^a$ for $a\ge1$, then $\mathcal T v\equiv\mathcal T v'\bmod n^{a+1}$. In the product expansion, the sum of the linear terms after taking out $n^a$ is a trace in the free algebra with basis $1,X,\ldots,X^{n-1}$ over the variable $X^n$. It is divisible by $n$. Equivalently the product is the determinant of multiplication by $v$, and its linear term is the trace of the adjugate times the perturbation. The adjugate is itself a multiplication map by Cayley–Hamilton. Higher terms have at least $n^{2a}$.

Thus $\mathcal T^a f-\mathcal T^{a-1}f$ is divisible by $n^a$ for $1\le a\le j$. It also vanishes at every root of $X^{R/n^a}-1$ by (7) and the norm definition. Since the polynomial is monic, the difference is divisible by the **product** $n^a(X^{R/n^a}-1)$. Its derivative at 1 is zero modulo $R$. All these iterates have value 1 there, so
$$
 M(\mathcal T^a f)\equiv M(f)\bmod R .
$$
Logarithmically differentiating the product for $\mathcal N^a f$ sums over all $n^a$th roots. Subtracting the levels $j$ and $j-1$ leaves the primitive trace. Hence
$$
 \mathcal D_R(A_{z,R})
 = n M(\mathcal N^j f)-M(\mathcal N^{j-1} f)
 \equiv (n\epsilon^j-\epsilon^{j-1})M(f)\bmod R .
$$
Here $\varphi$ acts on the derivative coefficient by $\epsilon$, by the symmetry of the array. Substitution of (5) proves (4).

## Step 4. Recover every solution, without a class number assumption

On elements and ideals use the multiplicative operator
$$
 \mathcal P(v)=\prod_b(\sigma_b^{-1}v)^{E_R(b)},\qquad b\in(\mathbb Z/R)^\times.
$$
Both characters $\chi_{\delta,R}$ and $\zeta_R^{\mathcal D_R}$ are raised by this operator to the weight $W_R/2$, a unit modulo $n$ by (2) of the [Jacobi product proof](norm-fibers.md#the-smaller-integral-jacobi-product).

Consider a prime ideal $\mathfrak z$ above $z\mid Q$, and put $r=n^{\min(j,v_n(S_z))}$. It is the extension of the prime below in $K_r$. Indeed the Frobenius in $K_R$ is indexed by $\sigma z$, of order $R/r$ by the binomial expansion. The summation of exponents in Step 3, iterated down to $r$, gives
$$
 \mathcal P(\mathfrak z)=(z^{R/r-1} A_{z,r})\mathcal O_{K_R}
$$
with the choice of prime below determining the Jacobi product. Formula (4) applies to the generator at level $r$. It also gives (1) for this generator at level $R$. For the trace use (3). For the symbol, the residue extension from $F_r$ to $F_R$ at $z$ has degree $R/r$. With $Z=z^d$ at level $r$ one has
$$
 \frac{Z^{R/r}-1}{R}\equiv\frac{Z-1}{r}\bmod n
$$
by the binomial expansion since $n$ is odd and $r\mid Z-1$. The reduction of $\delta$ has order $n$, so the symbol stays the same root of unity. The rational factor has no effect. This argument includes $r=R$.

Apply the construction to $\rho/\bar\rho$. Multiplying the displayed generators with the ideal multiplicities of $\rho/\bar\rho$ gives $\mathcal P(\rho/\bar\rho)$ up to a unit. The element on the left has absolute value 1 at every embedding. The product on the right has constant absolute value by the Jacobi norms, and this value is 1 by taking the ideal norm. The unit is therefore $\pm1$ and affects neither character. Both characters invert under conjugation, so the passage to $\rho/\bar\rho$ merely squares them. Cancelling the unit weight and the factor 2 now proves (1). As $\delta$ has order $n$ at the support, its character has order dividing $n$. Since $-8\epsilon e$ is a unit modulo $R$, the claimed divisibility of $\mathcal D_R$ follows. $\square$

The [existence test](correlation-tests.md) uses the vanishing of (2). The Jacobi sums supply enough integral arrays for the converse even at the higher levels.
