# Which character pairs actually occur on a norm equation?

January 1, 2027 · [The existence question and examples](correlation-tests.md) · [Local calculation](trace-moment.md) · [Earlier criterion](joint-obstruction.md)

The earlier criterion tested the **group generated** by the values on $\rho\bar\rho=D^4$. Here we determine the **set of values attained by individual solutions** on $\rho\bar\rho=D^2$. The smaller equation suffices. In particular, if there is an obstruction on a side, two specific character pairs must occur, including at exceptional indices. We have not shown that every simultaneous pass produces the obstruction.

## Setup and result

Let $k\ge7$ be odd with $p=2k-1,q=2k+1$ prime. Write
$$
 \theta^2=2,\quad (1+\theta)^i=A_i+P_i\theta,\quad Q_n=P_n,\quad
 \epsilon_n=(2/n),\quad x_n=(Q_n-\epsilon_n)/2=ne_n,\quad D=Q_pQ_q.
$$
Let $w=(3+\theta)/(3-\theta)$ and $\delta=(1+\theta)/(1-\theta)$. At $n=p,q$ the half power (H) is $w^{x_n}=1\bmod Q_n$. The periods $r_n,s_n$ are the first positive $a$ with $w^a=\pm\delta^j$ for some $j$, and with $w^{na}=\pm1$, respectively. Congruences are coefficientwise with a global sign.

Use $N=p^{J_p}q^{J_q}$ where $J_n\ge1$ and $n^{J_n+1}>Q_n+1$. It suffices to bound $v_n(S_z)\le J_n$ for all primes $z\mid Q_n$, $S_z=z-(2/z)$. For any odd divisor $R>1$ of $N$ write
$$
 F_R=\mathbb Q(\theta,\zeta_R),\qquad
 K_R=F_R^{\langle\tau\rangle},\qquad \tau(\theta)=-\theta,\quad \tau(\zeta_R)=\zeta_R^{-1}.
$$
Take compatible primitive roots. The bar denotes complex conjugation. The automorphisms $\sigma_b$ fixing $\theta$ and raising $\zeta_R$ to $b$ induce the full Galois group of $K_R$. Write $K=K_N$. On ideals of $K$ supported over $D$ use
$$
 c(\mathfrak a)=\big(\chi_w(\mathfrak a),\chi_\delta(\mathfrak a)\big),\qquad
 \chi_u(\mathfrak a)=\left(\frac u{\mathfrak a\mathcal O_{F_N}}\right)_N\in\mu_N .
$$
The power symbol at an unramified prime of residue size $Z$ reduces to $u^{(Z-1)/N}$. We have $c(\sigma_b\mathfrak a)=c(\mathfrak a)^b$. Rational ideals in this support have value 1 by conjugation, as $N$ is odd.

* In the **ordinary case**, $p\nmid e_p,q\nmid e_q$, use $\rho\in\mathcal O_K$ with $\rho\bar\rho=D^2$ and the value $c((\rho))$.
* In the **general case**, for one integral ideal $\mathfrak b$ in each class, prime to $14ND$, use
$$
 \rho\in\mathfrak b\bar{\mathfrak b}^{-1},\quad
 \rho\bar\rho=D^2,\quad
 \text{value } c\big((\rho)\bar{\mathfrak b}/\mathfrak b\big).
$$
Use the identity ideal for the principal class. As in the [earlier calculation](joint-obstruction.md#what-information-enters-a-test), the value can be evaluated by local symbols at $7,p,q$ with the correction $c(\mathfrak b)^{-2}$.

**Theorem 1.** Assume both (H). The values attained are exactly the subgroup
$$
 B=\langle c(\mathfrak z):\mathfrak z\mid D\rangle\subseteq\mu_N^2 .
$$
The general version always works. For a side $n\nmid e_n$ the ordinary solutions suffice for the projection to $n$, even if the other index is exceptional. The following statements are equivalent at either side with the appropriate convention.

1. The ratio is $r_n/s_n=n$.
2. The $n$-part of $B$ is noncyclic.
3. Two solutions have the prescribed values $(\zeta_n,1)$ and $(1,\zeta_n)$.

The values in 3 are in $\mu_N^2$ itself, with the other primary component trivial. When $n\nmid e_n$, the first prescribed value **alone** suffices. Multiplying either solution by $D$ gives the original right-hand side $D^4$ with exactly the same value.

### The local groups

The [local calculation](joint-obstruction.md#the-characters-retain-the-entire-relevant-part-of-the-local-orders) makes projection to $\mu_{n^{J_n}}$ faithful on the $n$-part of a norm-one residue at $z\mid Q_n$. This uses $n\nmid m(m-1)$ for the other twin $m$. All $z$ over the other $Q_m$ make trivial contributions at $n$ by (H) and $\gcd(x_p,x_q)=3$. In particular each $c(\mathfrak z)$ over $Q_n$ is purely $n$-primary. For fixed rational $z$ these pairs are conjugates of one another. They generate a cyclic group $C_z$, with the second coordinate of order $n$ since $\delta$ has order $n$ at every such $z$.

By the [cyclicity argument](joint-obstruction.md#cyclicity-and-the-two-witnesses), the $n$-part $B_n$ is cyclic exactly when $r_n=s_n$. It lies in $\mu_{n^{J_n}}\times\mu_n$. A noncyclic subgroup of this product contains the entire $n$-torsion, since a noncyclic finite abelian $n$-group has at least two cyclic factors. This proves the equivalence once attainment is known. When $n\nmid e_n$, (H) gives $B_n\subseteq\mu_n^2$. Its projection to the second coordinate is surjective, so $(\zeta_n,1)$ alone rules out cyclicity.

### The general construction

Every corrected ideal is integral and its product with its conjugate is $(D^2)$. Conversely, **every** integral ideal $\mathfrak a$ with $\mathfrak a\bar{\mathfrak a}=(D^2)$ occurs. Write
$$
 \mathfrak a=(D)\mathfrak d/\bar{\mathfrak d}.
$$
At a conjugate pair over $z^f\parallel D$, the exponents are $f+t,f-t$ for some $|t|\le f$. Choose $|t|$ copies of the appropriate prime in $\mathfrak d$ and none at self-conjugate primes. Choose $\mathfrak b$ in its inverse class and write $\mathfrak d\mathfrak b=(\gamma)$. Then $\rho=D\gamma/\bar\gamma$ gives this ideal.

To obtain any value in $C_z$ we can select at most two distinct, nonconjugate prime ideals over $z$ for $\mathfrak d$. Indeed for $g=c(\mathfrak z)$ of order $n^s$, one choice gives $g^{2b}$ with any $b$ prime to $n$. To obtain $g^t$ for $t$ nonzero modulo $n^s$ and divisible by $n$, write $t/2=1+(t/2-1)$ modulo $n^s$. Both summands are units, distinct even up to sign. They lift to automorphisms modulo $N$ by CRT. The two prime ideals are therefore distinct even up to conjugation by their values. The identity uses no primes. Different rational primes can be treated independently, so the resulting solutions attain all of $B$.

## The smaller integral Jacobi product

Take $R=n^j$ with $1\le j\le v_n(S_z)$ and $z\mid Q_n$. Put $m=8R$. Choose a prime $\mathfrak Z$ of $\mathbb Q(\xi)$ over $z$, where $\xi$ is primitive of order $m$, $\xi^8=\zeta_R$ and $\xi^R+\xi^{-R}=\theta$. Its residue field has size $Z=z^d$ with $d=1$ for $z\equiv1\bmod8$ and $d=2$ for $z\equiv5\bmod8$. The restriction to $K_R$ of $g_a:\xi\mapsto\xi^a$ is indexed by $\lambda(a)=a(2/a)\bmod R$. Its kernel $H$ has order four. Both $z$ and $h=4R-1$ belong to $H$ modulo $m$. The latter is 3 modulo 4, whereas $z$ is 1 modulo 4.

Let $\psi(t)$ be the $m$th root reducing to $t^{(Z-1)/m}$, and let $\phi=\psi^{m/2}$ be the quadratic character. Extend nontrivial characters by zero. Instead of the earlier self-pairing, use
$$
 J=\sum_t\psi(t)\phi(1-t),\qquad
 A_{z,R}=\prod_{a\in H/\langle z,h\rangle}g_a J .
$$
Frobenius fixes $J$. The substitution $t\mapsto1/t$ also fixes the sum after replacing $\psi$ by $\bar\psi\phi=\psi^h$, since $\phi(-1)=1$. Thus the product is well defined over $2/d$ representatives and belongs to $\mathcal O_{K_R}$. Its absolute square is $Z^{2/d}=z^2$. For the norm and valuations one may use
$$
 J=\psi(4)\sum_t\psi(t)\psi(1-t),
$$
by counting the preimages of $4t(1-t)$ and using $\sum\psi=0$.

More precisely, let $\mathfrak z_R$ be the prime in $K_R$ below $\mathfrak Z$. It has degree one. We have
$$
 (A_{z,R})=\prod_{b\in(\mathbb Z/R)^\times}
        (\sigma_b^{-1}\mathfrak z_R)^{E_R(b)},\qquad
 E_R(b)=\tfrac12\#\{1\le a<4R:(a,2n)=1,\ \lambda(a)=b\}. \tag{1}
$$
Indeed squaring the ideal restores the full product over $H/\langle z\rangle$ and the root of unity is immaterial. Apply the [valuation formula (6)](ray-obstruction.md#prime-ideal-exponents), whose proof uses only residue degrees one and two and $8R\mid Z-1$. The counts are also visibly even since $a\mapsto4R-a$ pairs the terms. In particular $E_R(b)+E_R(-b)=2$.

Write $W_R=\sum_{1\le a<4R,\ (a,2n)=1}(2/a)a^{-1}\bmod R$. The weight of (1) under the power character is $W_R/2$. Modulo $n$ this is $W_n/2$, by cancelling the complete blocks of length $8n$ in pairs $a,8n-a$. In the present setting
$$
 W_n=4e_n\bmod n . \tag{2}
$$
Indeed [the weight identity](ray-obstruction.md#the-weight-is-a-pell-quotient) gives $\delta^{n-\epsilon_n}\equiv1+n\theta W_n\bmod n^2$. Raise this to $n+\epsilon_n$ and compare with the [Pell quotient expansion](integral-quotient.md#the-difference-of-two-quotients).

### Attainment in the ordinary case

Take $R=n^{v_n(S_z)}$. Extending $\mathfrak z_R$ to $K$ gives a product of a number of primes prime to $n$, each with the same projected character, by the [degree calculation](joint-obstruction.md#why-the-ordinary-equation-suffices-when-the-pell-quotient-is-nonzero). Thus $c((A_{z,R})\mathcal O_K)$ generates $C_z$ by (1) and (2) if $n\nmid e_n$. Under (H) each $C_z$ then has order exactly $n$.

For each distinct $z\mid Q_n$ choose either $z$ itself or a conjugate of $A_{z,R}$. This realizes any value in $C_z$ exactly, since conjugation by $\sigma_b$ permits every nonzero exponent modulo $n$. Multiply the chosen elements over the rational primes and fill in the remaining factors of $D$ by rational integers. The absolute square is $D^2$. Using rational factors on the other side also shows that the individual projected claims give *pure* values. This completes Theorem 1. $\square$

## How many values are forced?

In the ordinary case choose one of the $n$ options just described at each $z\mid Q_n$, fixing a conjugate for each nonzero exponent. This gives $n^{\omega(Q_n)}$ distinct solutions on that side, where $\omega$ counts distinct prime factors. Different choices already differ on the ideals over at least one $z$, since values there differ. Their character map in additive coordinates is a linear map out of $\mathbb F_n^{\omega(Q_n)}$ onto $B_n$. Hence every value occurs equally often in this explicit family.

* In the cyclic case the image is a line, with $n^{\omega(Q_n)-1}$ choices per value.
* In the noncyclic case the image is the entire plane, with $n^{\omega(Q_n)-2}$ choices per value. Two independent uniform choices in this family give incompatible values with probability $(1-n^{-2})(1-n^{-1})$.

This is a dichotomy for each **actual** input. It supplies no probability that a given index is in the second case. The [coefficient test](trace-moment.md) isolates the value still needed without specifying any prime divisors.

## A gap for all corrected ideals

**Assume both (H).** Choose two integral ideals $\mathfrak a$ satisfying $\mathfrak a\bar{\mathfrak a}=(D^2)$ independently and uniformly, allowing repetition. Each is realized by a solution with class correction as above. Count **each ideal once**, irrespective of how many representatives give it. Then the proportion of pairs giving noncyclic character values is either **zero or greater than 92.8 percent**. It is zero exactly when both ratios are 1. This is a statement about the entire collection of corrected ideals for a fixed input. It gives no corresponding lower bound for uniformly chosen uncorrected algebraic integers.

### Exact distribution at one rational prime

For $z^f\parallel Q_n$, put $g=c(\mathfrak z)$ for one prime above $z$, $m=|C_z|=n^a$, $a\ge1$. No prime above $z$ is self-conjugate, since its value has odd order greater than 1 and conjugation inverts it. Write $h$ for the number of conjugate pairs above $z$. For each pair the two exponents in $\mathfrak a$ are $f+t,f-t$ with $-f\le t\le f$. The characters of the first primes are $g^b$ with $b$ running uniformly over units modulo $m$ up to sign. Indeed Galois acts transitively on primes and through all units on their values. Thus $\varphi(m)/2$ divides $h$, and our choices correspond to adding the exponents $2bt$ independently.

Write $A=(2f+1)^h$. The number of choices giving $v\in C_z$ is
$$
 \boxed{\frac{A+\kappa(m\,\mathbf1_{v=1}-1)}{m}},
 \qquad \kappa=\left(\frac{2f+1}{n}\right)^{2h/(n-1)}\in\{1,-1\}. \tag{3}
$$
Here $2f+1<n$ because $z\ge2n-1$ and $(2n-1)^{(n-1)/2}>(1+\sqrt2)^n>Q_n$ for $n\ge17$.

To prove (3), take any nontrivial Fourier character of $C_z$, of order $l=n^i$. Its sum over the choices is a product of $2h/\varphi(l)$ copies of
$$
 \prod_{u\in(\mathbb Z/l)^\times/\{\pm1\}}
 \sum_{t=-f}^f\zeta_l^{ut}.
$$
The factor 2 in the exponents permutes the units. The displayed product is real and its square is 1 by writing each sum as $\zeta_l^{-uf}(1-\zeta_l^{u(2f+1)})/(1-\zeta_l^u)$ and multiplying over all units. Reducing at a prime above $n$ gives $(2f+1)^{\varphi(l)/2}$, so its sign is the Legendre symbol in (3). The parity of $2h/\varphi(l)$ is independent of $i$, since $n$ is odd. All nontrivial Fourier sums thus equal $\kappa$. Fourier inversion proves (3).

### From the local counts to two witnesses

The point probabilities in (3) are within relative error
$$
 \frac{m-1}{A}\le \frac{n^a-1}{3^{n^{a-1}(n-1)/2}}
 \le \lambda_n:=\frac{n-1}{3^{(n-1)/2}}
$$
of the uniform distribution on $C_z$. The last bound follows by consecutive ratios in $a$.

If $B_n$ is noncyclic it has type $C_{n^b}\times C_n$ for some $b\ge1$, with $C_{n^b}$ here denoting an abstract cyclic group. Two of the local groups generate $B_n$. Indeed choose generators whose images span $B_n/nB_n$. The quotient by the group they generate then equals its own multiple by $n$, hence is trivial. The product of two independent uniform elements in those groups is uniform on $B_n$, by constant fiber size. The actual two local distributions give each value probability at least $(1-\lambda_n)^2/|B_n|$. Adding the independent contributions of all remaining primes preserves this bound.

For two uniform elements of $C_{n^b}\times C_n$ the probability of generating a noncyclic subgroup is $(1-n^{-2b})(1-1/n)$. Indeed if the first coordinates are both zero the subgroup is cyclic. Otherwise they generate a nonzero cyclic subgroup $U$. For the pair to generate a cyclic group its second coordinates must come from one homomorphism $U\to C_n$, giving exactly $n$ of the $n^2$ choices. This follows since a cyclic subgroup projecting onto $U$ then has order $|U|$ and projects isomorphically.

Consequently two independent corrected ideals give a noncyclic projection at this side with probability at least
$$
 (1-\lambda_n)^4(1-n^{-2})(1-1/n)\ \ge\
 (1-16/6561)^4(1-1/289)(1-1/17)>0.928 .
$$
Every genuine index is at least 17. If both $B_p,B_q$ are cyclic their product is cyclic, proving the other alternative. $\square$

The same counting proof works for one side in its own field with no half-power assumption, since it only uses local faithfulness and $C_z\subseteq\mu_{n^{J_n}}\times\mu_n$. For example at $n=17$ in $K_{17}$ each of the two primes has $h=8,f=1$. Formula (3) gives 385 choices for the identity and 386 for each other value. By [independence of the two directions](correlation-tests.md#examples-and-replay), the 289 fibers among the $3^{16}$ ideals have sizes $385^2$, $385\cdot386$ or $386^2$ according as two, one or zero local components are trivial. These are ideal counts, distinct from the count of reference arrays.

The gap does not prove that the positive alternative ever occurs under both (H). It quantifies how often the two witnesses must occur **if a single incompatible pair exists**. It also does not give an efficient way to sample these ideals without the prime decompositions.

## What can fail if we omit the class correction?

There is a concrete limitation even if we allow arbitrarily high powers of the indices. This example concerns extending the theorem **without** the half powers. It does not settle whether the correction can be omitted under both (H).

At $k=15$ we have
$$
 P_{29}=44560482149\ \text{prime},\qquad
 P_{31}=61\cdot1301\cdot3272609,\qquad
 31\mid e_{31}.
$$
The three prime factors $z$ in order have $u_z=S_z/31=2,42,105568$, all prime to 31. Direct powering gives
$$
 w^{u_z}=\delta^{b_z u_z}\bmod z,\qquad (b_z)=(8,1,30).
$$
The [two-prime test](period-gap.md#two-prime-divisors-suffice) gives $r_{31}=31s_{31}$. Yet for **every** $N=29^i31^j$ with $i,j\ge1$ and **every integral** $\rho\in K_N$ with $\rho\bar\rho=D^{2a}$, $a\ge1$, the 31-part of $\chi_\delta((\rho))$ is trivial. Consequently all uncorrected character pairs together generate a cyclic group. Indeed their 31-parts lie on one axis, and their 29-parts come only from the single prime $P_{29}$ since $29\nmid S_z$ at the three displayed factors. The full half power at 31 fails.

**Proof.** First use just $P_{31}$ and the tower $K_{31^j}$. The three primes all have depth one, so each prime of $K_{31}$ above them has a single extension to every higher level. The Frobenius index $(2/z)z$ has order $31^{j-1}$ modulo $31^j$. An integral solution $\alpha\bar\alpha=P_{31}^{2a}$ at that level therefore has invariant ideal over $K_{31}$. The quotient of any relative conjugate by $\alpha$ is a unit of absolute value 1 at every embedding, hence $\pm1$. The relative Galois group has odd order, so $\alpha\in K_{31}$.

We have $\delta^{30}\equiv1\bmod31^2$. Thus $\delta$ is locally a 31st power above 31 by [successive lifting](ray-obstruction.md#removing-the-contribution-at-the-auxiliary-prime). Since $\delta$ is a global unit, the product formula makes its 31st power character trivial on $(\alpha)$ at level 31. The same value holds at every higher level. At a residue field of size $Z$ in $F_{31}$ the extension degree is $31^{j-1}$ and
$$
 (Z^{31^{j-1}}-1)/31^j\equiv (Z-1)/31\bmod31
$$
by binomial expansion. The order of $\delta$ at the three primes is 31.

Now take the norm of $\rho$ from $K_N$ to $K_{31^j}$. With $R=31^j$ and $h=[K_N:K_R]$, this gives an integral solution of norm $D^{2ah}$ there. All primes above $P_{29}$ in $K_R$ are fixed by complex conjugation. Indeed the Frobenius index $(2/P_{29})P_{29}$ is $-1\bmod31$, so its order modulo $R$ is even and its powers include $-1$. The exponents at those primes must all be $ah$. After dividing by $P_{29}^{ah}$ we are in the preceding paragraph.

Finally $F_N=K_N F_R$ and $K_N\cap F_R=K_R$ by the definition of $\tau$. Thus the norm just taken agrees with the norm in the $F$ fields. Raising $\chi_{\delta,N}$ to $29^i$ gives the $R$th power character of this norm. At each prime this follows by writing $(Z^f-1)/(Z-1)\equiv f\bmod R$ for the relative residue degree $f$ and lower residue size $Z$. Rational factors contribute trivially. This proves the claim. $\square$

The [checker](check_norm_fibers.py) verifies the factorizations, depths, local exponents, congruence at 31 and failure of (H). The descent and product formula are written arguments.
