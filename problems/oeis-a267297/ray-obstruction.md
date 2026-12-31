# Detecting local powers by a norm equation and reduction modulo 7

January 1, 2027 · [Application to both Pell neighbours](universal-tests.md) · [Binary forms](binary-obstruction.md)

Here $w=(3+\theta)/(3-\theta)$, $\delta=(1+\theta)/(1-\theta)$ and $\theta^2=2$. We give an exact test for $w$ to be an $\ell$th power in the norm-one group at every prime divisor of a given modulus. For the case where $\ell$ itself is the Pell index, a comparison of two residues tests the return ratio instead.

The norm equation has **fixed right-hand exponent 4** for all the odd primes $\ell$ in the theorem. The degree of the field grows with $\ell$. Describing the forbidden representations does not show that one always exists.

## Statement

Take a prime $\ell\ge5$ other than 7 and assume
$$
 \ell^2\nmid P_{\ell-(2/\ell)} . \tag{1}
$$
Let $\zeta$ be a primitive $\ell$th root of unity. Define
$$
 F=\mathbb Q(\theta,\zeta),\qquad K=F^{\langle\tau\rangle},
 \quad\tau(\theta)=-\theta,\quad\tau(\zeta)=\zeta^{-1}.
$$
The bar denotes complex conjugation, which fixes $\theta$. The two fields $\mathbb Q(\theta)$ and $\mathbb Q(\zeta)$ have coprime discriminants. Thus $K$ has degree $\ell-1$. For $b\in\mathbb F_\ell^\times$ let $\sigma_b$ fix $\theta$ and take $\zeta$ to $\zeta^b$. These automorphisms restrict to all of $\operatorname{Gal}(K/\mathbb Q)$.

Let $M>1$ be coprime to $14\ell$, with every prime factor $z\equiv1\bmod4$. Consider
$$
 \mathcal R_\ell(M)=\{\rho\in\mathcal O_K:\rho\bar\rho=M^4\}.
$$
This set is finite since all complex absolute values are $M^2$. We also use the following residue for elements or fractions that are units at 7. Write $f=\operatorname{ord}_\ell(7)$, fix a prime $\mathfrak P$ of $F$ over $3+\theta$ and let $[b^{-1}]$ denote a positive representative modulo $\ell$. In the residue field of size $7^f$ put
$$
 \Omega(\rho)=
 \left(\prod_{b\in\mathbb F_\ell^\times}\sigma_b(\rho)^{[b^{-1}]}\right)^{(7^f-1)/\ell}\bmod\mathfrak P . \tag{2}
$$
Changing $\mathfrak P$ preserves comparisons for equality.

**Theorem 1.** Suppose $\delta$ is an $\ell$th power in the norm-one group at every $z\mid M$. Then the following conditions are equivalent.

1. $w$ is an $\ell$th power in each of those groups.
2. Every $\rho\in\mathcal R_\ell(M)$ satisfies $\Omega(\rho)=1$.

For the [Pell application](universal-tests.md#setting) take $M$ to be the part of $P_n$ prime to $\ell$, where $n\ne\ell$ is a prime index in a genuine pair. The hypothesis on $\delta$ is automatic since its order is $n$. It holds for the part of $P_pP_q$ prime to $\ell$ when $\ell\notin\{p,q\}$. If $\ell$ does not divide any of the half-power exponents being used, the corresponding passes force condition 1 by Bézout.

**Short form.** When 7 generates $\mathbb F_\ell^\times$ and $M\equiv1\bmod7$, condition 2 reduces to
$$
 \boxed{\rho^{(7^{(\ell-1)/2}+1)/\ell}\equiv1\bmod7\mathcal O_K
       \quad(\rho\bar\rho=M^4).} \tag{3}
$$
Indeed 7 is inert in $K$, as $(2/7)=1$. The factors in (2), after the outer power, all equal $\rho^{(7^f-1)/\ell}$ because each $\sigma_b$ acts as a power of Frobenius with exponent congruent to $b$ modulo $\ell$. Their number is prime to $\ell$. Conjugation acts as the middle Frobenius power, so the order of $\rho$ modulo 7 divides $7^{f/2}+1$. Removing $7^{f/2}-1$ from the test exponent is valid since it is coprime to $\ell$. The same simplification applies to comparisons whose quotient has norm 1 modulo 7.

## From power symbols to the residue test

For a unit $u$ at the prime under consideration with $\tau u=u^{-1}$ and $\sigma_b u=u$, define a multiplicative character on ideals of $K$ away from $14\ell$ by
$$
 \chi_u(\mathfrak a)=\left(\frac{u}{\mathfrak a\mathcal O_F}\right)_\ell .
$$
We use $u=w,\delta$ or their products. The power symbol at a prime $\mathfrak q$ is the root of unity reducing to $u^{(N\mathfrak q-1)/\ell}$. In particular
$$
 \chi_u(\sigma_b\mathfrak a)=\chi_u(\mathfrak a)^b. \tag{4}
$$

At an odd prime $z\mid M$ put $\sigma=(2/z)$ and $S_z=z-\sigma$. The norm-one group has order $S_z$. The Frobenius of $z$ in $K$ is indexed by $\sigma z\bmod\ell$. Thus $z$ splits completely in $K$ exactly if $\ell\mid S_z$. When $\ell\nmid S_z$ the power condition is automatic, and every character above $z$ is trivial since the local order divides $S_z$.

When $\ell\mid S_z$, take any $\mathfrak z\mid z$ in $K$. In the split quadratic case the two primes of $F$ over $\mathfrak z$ give identical symbols, as $\tau$ inverts both $u$ and the roots of unity. Their product is trivial exactly when $u^{S_z/\ell}=1$. In the inert quadratic case the single symbol reduces to $u^{(z^2-1)/\ell}$. Here $\ell\nmid z-1$, giving the same criterion. This proves that $\chi_u(\mathfrak z)$ is trivial exactly for a local $\ell$th power.

### Removing the contribution at the auxiliary prime

For $u=w,\delta$, define $c(u)$ by
$$
 u^{\ell^2-1}\equiv1+\ell c(u)\theta\bmod\ell^2 .
$$
Frobenius and the norm-one condition give this form. The coefficient is additive under multiplication. If $\epsilon=(2/\ell)$ then $\delta^{\ell-\epsilon}\equiv1\bmod\ell$ and
$$
 \delta^{\ell-\epsilon}-1 =
 \frac{2\theta P_{\ell-\epsilon}}{(1-\theta)^{\ell-\epsilon}} .
$$
Condition (1) is therefore equivalent to $c(\delta)\ne0$. Choose $a$ so that $v=w\delta^a$ has $c(v)=0$. At each completion of $\mathbb Q(\theta)$ above $\ell$, $v$ is an $\ell$th power. Indeed taking $\ell$th powers maps $1+\ell\mathcal O$ onto $1+\ell^2\mathcal O$ by the binomial expansion and successive lifting in this unramified field. The exponent $\ell^2-1$ is coprime to $\ell$.

For $\rho\in\mathcal O_K$ supported on primes above $M$ we now have
$$
 \chi_v((\rho))=B(\rho)^2,\qquad
 B(\rho)=\prod_{\mathfrak Q\mid(3+\theta)}\left(\frac{\rho}{\mathfrak Q}\right)_\ell,
 \qquad \Omega(\rho)=B(\rho)^f\bmod\mathfrak P . \tag{5}
$$
For the first equality apply the product formula for norm residue symbols in $F$, with a uniformizer in the second slot acting by arithmetic Frobenius. See Sharifi, [*Algebraic Number Theory*, §10.10](https://www.math.ucla.edu/~sharifi/notes/algnum-ch10.html) and [§9.3](https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html). There is no contribution at $\ell$. The valuations of $v$ at the primes over $3+\theta$ and $3-\theta$ are $+1$ and $-1$. Their contributions combine to the square since $\tau$ fixes $\rho$ and inverts $\zeta$. All remaining primes outside $(\rho)$ give trivial symbols. For the second equality in (5), transport each factor of (2) back to $\sigma_b^{-1}\mathfrak P$. The inverse exponent cancels the action on $\zeta$. Each prime over $3+\theta$ occurs $f$ times. In particular $\Omega$ and $\chi_v$ detect exactly the same equalities. These identities extend to quotients by multiplicativity.

Under the hypothesis on $\delta$, $\chi_v=\chi_w$ on all ideals supported above $M$. This proves the forward implication of Theorem 1. The converse needs enough elements of $\mathcal R_\ell(M)$ to detect a single offending prime, even if its prime ideals are not principal.

## Why a single local failure supplies an integral witness

**Detection lemma.** Suppose $\chi$ is a multiplicative character on the ideals supported above $M$ with values in $\mu_\ell$, satisfying (4) and trivial above primes that do not split completely in $K$. Under (1), if $\chi$ is nontrivial on any prime ideal there is $\rho\in\mathcal R_\ell(M)$ with $\chi((\rho))\ne1$.

Here is a construction by Jacobi sums, including the valuation argument. It needs no class number assumption. Put $m=8\ell$, $A=\mathbb Q(\zeta_m)$ with $\zeta_m^8=\zeta$ and $\theta=\zeta_m^\ell+\zeta_m^{-\ell}$. The restriction to $K$ of the automorphism indexed by $a\in(\mathbb Z/m)^\times$ is indexed by
$$
 \lambda(a)=a(2/a)\bmod\ell .
$$
The kernel $H$ has order 4. Choose $\mathfrak z$ with $\chi(\mathfrak z)\ne1$, lying above $z$. Then $z$ splits completely in $K$ and $z\bmod m$ belongs to $H$. Its order $d$ there is 1 or 2. Choose $\mathfrak Z$ over $\mathfrak z$ in $A$. Its residue field has size $Z=z^d$.

Lift $t^{(Z-1)/m}$ in that field to a character $\psi(t)$ valued in $\mu_m$, with $\psi(0)=0$. Let $J=\sum_t\psi(t)\psi(1-t)$. Then $J\bar J=Z$. For example the Gauss sums for $\psi,\psi^2$ have absolute value $\sqrt Z$ by additive orthogonality. Grouping the terms of the squared Gauss sum for $\psi$ by the sum of the two arguments gives $J$ times the Gauss sum for $\psi^2$. Neither character is trivial. Frobenius substitution fixes $J$ under the automorphism indexed by $z$. Consequently, writing $g_h$ for the automorphism of $A$ indexed by $h$, the element
$$
 \alpha=\prod_{h\in H/\langle z\rangle}g_h J
$$
is independent of representatives, belongs to $\mathcal O_K$ and satisfies $\alpha\bar\alpha=Z^{4/d}=z^4$.

### Prime ideal exponents

For a unit $a\bmod m$ represented by $1\le a<m$, write $[a]_m$ for this representative. We claim
$$
 v_{\mathfrak Z}(g_a J)=
 \#\{s\in\langle z\rangle:[as]_m<m/2\}. \tag{6}
$$
Indeed, reducing $g_aJ$ gives $\sum_t t^B(1-t)^B$ for $B=a(Z-1)/m$. In the expansion the only positive multiple of $Z-1$ that can occur as an exponent is $Z-1$ itself. Thus the sum is nonzero precisely if $\binom B{Z-1-B}$ is nonzero modulo $z$. By expanding $(1+T)^B$ using $(1+T)^z=1+T^z$, this happens precisely when each base-$z$ digit of $B$ is at least $(z-1)/2$.

For $d=1$ this means $a>m/2$. For $d=2$ let $b=[az]_m$ and write $za=mi+b$, $zb=mj+a$. The digits of $B$ are $i,j$ since $B=zi+j$. They are both at least $(z-1)/2$ precisely if $a,b$ are both above $m/2$. For example, if $a<m/2<b$ then $2mi=2za-2b<m(z-1)$. If both are below, their digit sum falls short. If both are above, the claim follows by taking floors. The conjugate uses the complementary digits. As $z$ is unramified and $J\bar J=z^d$, the two valuations sum to $d$. In the mixed case both are positive, so both are 1. This proves (6).

It follows that the exponent at $\sigma_b^{-1}\mathfrak z$ in $(\alpha)$ is the number of $a<m/2$ with $\lambda(a)=b$, using only units modulo $m$. By (4),
$$
 \chi((\alpha))=\chi(\mathfrak z)^{W_\ell},\qquad
 W_\ell=\sum_{\substack{1\le a<4\ell\\(a,2\ell)=1}}
 \frac{(2/a)}{a}\pmod\ell . \tag{7}
$$
All rational principal ideals in the support have trivial character by (4), since they are fixed by every $\sigma_b$. Thus $\rho=(M/z)^2\alpha$ will prove the lemma if $W_\ell\ne0$.

### The weight is a Pell quotient

In $\mathbb Z[\zeta_8]$ one has
$$
 \boxed{\delta^{\ell-(2/\ell)}\equiv1+\ell\theta W_\ell\bmod\ell^2.} \tag{8}
$$
To see this put $x=\zeta_8$ with $x+x^{-1}=\theta$. Write
$$
 S(X)=\sum_{j=1}^{\ell-1}X^j/j
 \equiv\frac{1-X^\ell-(1-X)^\ell}{\ell}\pmod\ell,\qquad
 R(X)=S(X)/(1-X^\ell).
$$
The binomial expression is divided as an integral polynomial before reduction. For any primitive eighth root $y$, the sum of $y^a/a$ over $1\le a<4\ell$, $\ell\nmid a$, is $2R(y)$ modulo $\ell$ by the four geometric blocks of length $\ell$. Selecting odd $a$ and adding the evaluations at $x,x^{-1}$ gives
$$
 \theta W_\ell=2(R(x)-R(-x))\bmod\ell,
$$
since $R(x^{-1})=R(x)$. Let $A_\pm=(1\pm x)^\ell/(1\pm x^\ell)$, both 1 modulo $\ell$. Then $R(x)-R(-x)\equiv(A_+-A_-)/\ell\bmod\ell$. Finally $((1+x)/(1-x))^2=\delta$, and replacing $x$ by $x^\ell$ replaces $\delta$ by $\delta^{(2/\ell)}$. Expanding $(A_+/A_-)^2$ now gives (8). By (1) the weight is nonzero. This finishes the lemma and the reverse implication of Theorem 1.

## When the auxiliary prime is the Pell index

Let $\ell=n$, $M=Q=P_n$, and keep (1). For a genuine index $n$, (1) is equivalent to $n\nmid e_n$ by [the quotient calculation](integral-quotient.md#the-difference-of-two-quotients). Take $\lambda_0=\zeta-1$. For $\rho\in\mathcal R_n(Q)$ define $d(\rho)\in\mathbb F_n$ by the expansion
$$
 \rho\equiv c\big(1-d(\rho)\lambda_0/\theta\big)\bmod\lambda_0^2,\qquad c\in\mathbb F_n^\times .
$$
This is well defined. The coefficient ring at this order is $(\mathbb F_n[\theta]/(\theta^2-2))[\lambda_0]/(\lambda_0^2)$, since $n$ is unramified in the quadratic field and the cyclotomic ramification index is $n-1$. Invariance under $\tau$ makes the constant coefficient rational and the linear coefficient a multiple of $\theta$. The norm condition makes the constant invertible. The function $d$ adds under multiplication.

Use the reference element
$$
 R_0=Q\zeta^{-1}\frac{\delta-\zeta}{\delta-\zeta^{-1}} .
$$
It is fixed by $\tau$, is integral since $\prod_{j=1}^{n-1}(\delta-\zeta^j)=Q(1-\theta)^{1-n}$, and satisfies $R_0\bar R_0=Q^2$. Its normalized linear coefficient is $-(\delta+1)/(\delta-1)=-1/\theta$, so $d(R_0)=1$.

**Theorem 2.** The smaller ratio $r_n=s_n$ requires
$$
 \boxed{\Omega(\rho)=\Omega(R_0)^{d(\rho)}
      \quad\text{for every }\rho\in\mathcal R_n(Q).} \tag{9}
$$
A single failure proves $r_n=ns_n$, independently of the half power. If $n^2\nmid z-(2/z)$ at every prime $z\mid Q$, the condition is also sufficient.

**Proof.** For the Pell unit $\delta$, the power character on principal ideals supported above $Q$ satisfies
$$
 \chi_\delta((\rho))=\chi_\delta((R_0))^{d(\rho)} . \tag{10}
$$
In fact, if the linear coefficient vanishes, raising $\rho$ to $n-1$ gives a unit congruent to 1 modulo $\lambda_0^2$. At a prime over $n$ this pairs trivially with $\delta$ in the $n$th norm residue symbol. To recall why, write $U_i=1+\lambda_0^i\mathcal O$ in the local field. Raising $\delta$ to $n^2-1$ puts it in $U_{n-1}$. Also $U_{n+1}$ consists of $n$th powers by successive lifting from depth 2. For $X,Y$ of positive valuations with sum at least $n+1$, the Steinberg identity gives
$$
 [1+X,1+Y]=[1+XY/(1+X),-X(1+Y)]^{-1}=1.
$$
The zero cases are immediate. See [the local calculation](norm-seven.md#3-compute-the-reciprocity-correction). Since $\delta$ is a global unit, the product formula now gives trivial character for $d=0$. Apply this to $\rho/R_0^{d(\rho)}$ with an integer lift of the exponent to get (10).

There is a prime $z\mid Q$ with $n^2\nmid S_z$. Otherwise multiplying $z\equiv(2/z)\bmod n^2$ with multiplicity gives $Q\equiv(2/Q)=(2/n)\bmod n^2$, contradicting $n\nmid e_n$. At this prime the character of $\delta$ is nontrivial since $\delta$ has order $n$. Thus (10) and the detection lemma imply $\chi_\delta((R_0))\ne1$.

Use the same $v=w\delta^a$ as in (5). Equations (5), (10) and the detection lemma show that (9) holds if and only if
$$
 \chi_v=\chi_\delta^j\quad\text{on all ideals supported over }Q
 \quad\text{for some }j\bmod n . \tag{11}
$$
Indeed choose $j$ by matching the values on $(R_0)$. If (9) holds, the quotient character is trivial on all $(\rho)$ in the lemma and hence everywhere in the support. Conversely (11) implies (9) immediately. By the local interpretation, this says that for some **common** $b=j-a$ the element $w\delta^{-b}$ is an $n$th power at every $z\mid Q$.

If $r_n=s_n$, the group generated by $w,\delta$ is cyclic by [the single-side argument](twin-blocks.md#removing-one-component-from-both-ratios). Its $n$-part has order exactly $n$. Otherwise the element $\delta$ of order $n$ would be an $n$th power in this group, contradicting the prime with $n^2\nmid S_z$. Thus one can choose $b$ with $w\delta^{-b}$ of order prime to $n$, proving (11).

Conversely if $n^2\nmid S_z$ everywhere, a local $n$th power has order coprime to $n$. This remains true on lifting to powers of $z$ since the kernel is a $z$-group and $n\nmid Q$. Then $w\delta^{-b}$ and $\delta$ have coprime orders modulo $Q$ and generate a cyclic group, giving the smaller ratio. At primes with $n^2\mid S_z$, local $n$th powers may still have order divisible by $n$. This is why the converse has an extra hypothesis. $\square$

The [higher-power test](joint-obstruction.md) removes the restriction on $S_z$ in the converse. It also treats $n\mid e_n$ by allowing a finite list of fractional ideals.

The [computational record](universal-tests.md) includes explicit witnesses for (3) with $\ell=5,11$ and for (9) at $n=17$.
