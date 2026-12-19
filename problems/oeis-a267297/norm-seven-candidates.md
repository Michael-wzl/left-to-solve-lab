# How restrictive is the norm-7 condition on large candidate primes?

December 19, 2026 · [Prediction and actual returns](norm-seven.md)

Let $n\ge5$ be prime, $n\ne7$ and $n\nmid e$. Use the notation of the linked proof, in particular
$$
\delta=-(1+\sqrt2)^2,\qquad w=(3+\sqrt2)/(3-\sqrt2),\qquad b=b_n=j/e\bmod n.
$$
Choose an integer representative of $b$. This note counts rational primes in a comparison set. For fixed $n$ the true prime divisors of $P_n$ form a finite subset. The calculation supplies **no probability for an actual divisor**.

## The comparison

Fix a reduced class $c\bmod56$ with $c\equiv1$ or $5\bmod8$. This holds fixed both the splitting sign $\sigma=(2/c)$ and the quadratic character at 7. Consider primes $z\equiv c\bmod56$ satisfying $n\mid z-\sigma$. In the norm-one group modulo $z$, write $o_n(x)$ for the largest power of $n$ dividing the order of $x$.

* The first set requires $o_n(\delta)=n$ and $o_n(w)\le n$.
* The second set also requires $o_n(w\delta^{-b})=1$.

The first set retains the $n$-parts of two older requirements. At a true prime factor, $\delta$ has order exactly $n$. The earlier local test requires $w^{2ne}=1$, so $o_n(w)\le n$. [Equation (4)](norm-seven.md#a-discrepancy-at-one-divisor-forces-a-factor-in-every-return) gives the second condition for every factor of a passing modulus. In this comparison we impose no conditions on the parts of the orders prime to $n$.

**Theorem.** For each fixed $n$ the two sets have natural densities among all primes
$$
\frac{n}{\varphi(56)(n^2+n+1)}
\quad\text{and}\quad
\frac{1}{\varphi(56)(n^2+n+1)}.
$$
Thus the second condition retains exactly $1/n$ in relative density. The same fraction applies separately at every fixed depth $d=v_n(z-\sigma)\ge1$.

**Uniform version under GRH.** Assume GRH for Dedekind zeta functions. For any fixed $\eta>0$, as $n$ tends to infinity with $Y\ge n^{4+\eta}$, the relative fraction in $Y<z\le2Y$ is $(1+o_\eta(1))/n$. This includes exponentially large candidate primes. We make no claim that an actual factor occurs in the interval, or that any actual factor fails.

## Two independent powers

Put $N=n^d$ and $F=\mathbb Q(\zeta_{56 n^{d+1}})$. Take real roots
$$
D=\delta^{1/N},\qquad V=w^{1/N},\qquad E=F(D,V).
$$
These extensions are Galois over $\mathbb Q$ because the conjugates of $\delta,w$ are their inverses and $F$ contains $\sqrt2$ and all $N$th roots of unity.

We have $[E:F]=N^2$. Indeed, the group over $F$ embeds by multiplication on the two roots into $\mu_N^2$. Any proper subgroup is annihilated by a nontrivial character. This would give $D^iV^j\in F$ with $0\le i,j<N$ not both zero. All conjugates of that real element in $F$ are real since $F/\mathbb Q$ is abelian. Its $N$th power is in $\mathbb Q(\sqrt2)$, and $N$ is odd, so uniqueness of the real root puts the element itself in $\mathbb Q(\sqrt2)$. The valuation at $(3+\sqrt2)$ forces $N\mid j$. Then $D^i$ is a unit of $\mathbb Z[\sqrt2]$, and the [fundamental unit](rank-count.md#joint-distribution-at-2-and-3) $1+\sqrt2$ gives $N\mid 2i$, a contradiction. This argument also works over $\mathbb Q(\zeta_{56N})$.

For any allowed class modulo $56 n^{d+1}$ with exact depth $d$, the choices of Frobenius above that class are parametrized by $i,j\bmod N$ via
$$
D\mapsto\zeta_N^i D^\sigma,\qquad V\mapsto\zeta_N^j V^\sigma .
$$
On reduction, the two multipliers give $\delta^{(z-\sigma)/N}$ and $w^{(z-\sigma)/N}$. The remaining exponent $(z-\sigma)/N$ is prime to $n$, so these multipliers have orders $o_n(\delta),o_n(w)$. Changing the prime of reduction multiplies both exponents by the same unit modulo $N$, preserving all conditions below.

There are $n-1$ choices of $i$ of additive order $n$ and $n$ choices of $j$ of order at most $n$. For each such $i$, exactly one $j$, namely $bi$, satisfies the second condition. The [Chebotarev density theorem](https://arxiv.org/pdf/0812.2222#page=32) applies to these conjugacy-stable sets. The classes with the prescribed $c$ and exact depth $d$ have density
$$
\frac{n-1}{\varphi(56 n^{d+1})}=\frac1{\varphi(56)N}.
$$
Multiply by $(n-1)n/N^2$ or $(n-1)/N^2$ and sum the geometric series over $d\ge1$. The tail with $d\ge d_0$ is bounded by the density of $z\equiv\sigma\bmod n^{d_0}$, which tends to zero for fixed $n$. This proves the unconditional statement.

## Uniformity as the index grows

It suffices to count a few single Frobenius elements and bound the exceptions. In the class $c\bmod56$, impose $z\equiv\sigma\bmod n$. Denote this set by $A$, and let $A_2$ be its subset with $z\equiv\sigma\bmod n^2$. Write $H(x)$ for the condition $x^{(z-\sigma)/n}=1\bmod z$, and put $U=w\delta^{-b}$.

* The first set is contained in $A$ and contains $A$ with $A_2$ and $A\cap H(\delta)$ removed.
* The second set is contained in $A\cap H(U)$. From that upper set remove $A_2\cap H(U)$ and $A\cap H(U)\cap H(\delta)$ to obtain a lower set. Both inclusions follow at depth 1 since then $H(x)$ tests exactly $o_n(x)=1$.

Writing $f=\varphi(56)$, the densities of $A$ and $A\cap H(U)$ are $1/(f(n-1))$ and $1/(fn(n-1))$. Each exception in the first line has density $1/(fn(n-1))$ and each in the second has density $1/(fn^2(n-1))$. To see this, start with the prescribed cyclotomic class modulo $56n$ or $56n^2$, and adjoin one $n$th root for each required $H$. The degree increases by $n$ each time by the preceding argument, since the change from $(\delta,w)$ to $(\delta,U)$ is invertible on exponents. Each condition prescribes the image of that root as itself to the power $\sigma$. Together they specify a single Frobenius element in the corresponding field. It is central because the zero multipliers in additive notation are preserved by conjugation.

These fields have degrees polynomial in $n$ and ramify only at $2,7,n$. For $U$, which may have a large exponent $b$, this follows also by embedding its root in the field with both roots. By [Zywina, Proposition A.3(i)](https://arxiv.org/pdf/0812.2222#page=32), under GRH each such count in the interval is its density times $\operatorname{Li}(2Y)-\operatorname{Li}(Y)$ with error $O(\sqrt Y\log(nY))$. The two relative errors against the respective upper counts are bounded by
$$
O\!\left(\frac1n+\frac{n^2\log^2(nY)}{\sqrt Y}\right).
$$
This tends to zero uniformly for $Y\ge n^{4+\eta}$, proving the assertion. The same comparison would work for any prescribed $b$. The main proof is what identifies the correct $b_n$ for the specified input.
