# How much of each component can a proper divisor carry?

December 31, 2026 · [The two components and the example at 1301](twin-blocks.md) · [Lean](TwinBlocks.lean) · [R1.H2](https://lefttosolve.com/p/oeis-a267297.R1.H2)

Let $p=2k-1,q=2k+1$ be prime with $k\ge7$ odd. For $n=p,q$ use the [factorization](twin-blocks.md#two-consecutive-integers) $Q=P_n=2fg+\epsilon$, with $\epsilon=(2/n)$, $n\mid f$ and $\gcd(f,g)=1$.

**Theorem.** Let $Q=mt$, $1<m\le t$. Choose either component $B=f$ or $g$ and either sign $\sigma$. Put
$$
 L=\gcd(B,m-\sigma)=\gcd(B,t-\epsilon\sigma),\qquad
 D=\sigma m+\epsilon\sigma t-2 .
$$
Then
$$
 \boxed{L^4\le Q(8+14|D|),\qquad L^5<32Q^2.} \tag{1}
$$
The fourth-power inequality sees the sizes of both factors. For example, if they are comparable, $L=O(Q^{3/8})$. With $\epsilon=-1$, the dependence is on $|t-m|+O(1)$.

The result bounds a whole product of prime powers in either component. The [earlier bound](large-local.md) gives a smaller exponent $17/54$ for a **single** prime power. Neither statement implies the other for general products. No order hypothesis is needed for (1).

## Application to local periods

Assume the half power $w^{fg}=1\bmod Q$. At any prime $z\mid Q$ let $t_z$ be the order of $w^n$ modulo $z$. It is also the order modulo the corresponding full prime power in $Q$, since $t_z$ lifts by a power of $z$ and $z\nmid fg$. Write
$$
 u_z=\gcd(t_z,f/n),\qquad v_z=\gcd(t_z,g),\qquad t_z=u_zv_z .
$$
These are the orders of the two projected powers of $w^n$. If $Q$ is composite then at **every** $z$
$$
 \boxed{nu_z<2Q^{2/5},\qquad v_z<2Q^{2/5}.} \tag{2}
$$
Indeed, $\delta$ has order $n$ at $z$ and the norm-one group has order $S_z=z-(2/z)$. Thus $n t_z\mid S_z$, since $w^{S_z}=1$ and $n\mid S_z$. Take the factorization $z\cdot(Q/z)$ in (1) with the sign at $z$ equal to $(2/z)$. Interchanging factors changes that sign to $\epsilon(2/z)$.

Both $f,g$ are at most $\sqrt{2Q}$ by the quadratic identities below. As $2fg=Q-\epsilon$, both exceed $\sqrt Q/4$. In particular
$$
 \frac{f/n}{u_z}>\frac{Q^{1/10}}{8},\qquad
 \frac{g}{v_z}>\frac{Q^{1/10}}{8}. \tag{3}
$$
Even if the order is very large, it must omit an exponentially growing factor from **each** component at each prime divisor. A simultaneous pass with either local quotient at most $Q^{1/10}/8$ would therefore require primality on that side.

For $Q=xy$ with $x,y$ prime, possibly equal, (2) and (3) also hold with the two components of the **full** order $T$ in place of $u_z,v_z$. The Jacobi symbol $(2/Q)=\epsilon$ by the residues of $P_n$ modulo 8. Hence the signs in (1) are the correct two local signs. Both local components divide the corresponding common gcd there, so their least common multiple does too. With more factors, different primes could supply different parts of $T$. Applying (3) directly to their least common multiple would need a further argument.

## Proof of the factor bound

Write $C$ for the other component. In the notation of the [table](twin-blocks.md#two-consecutive-integers), if $B$ is the Pell number in its row, set $(a,b)=(2,1)$. Otherwise set $(a,b)=(1,2)$. Define
$$
 R(U,V)=aU^2-4UV+bV^2 .
$$
In either orientation $R(B,C)=\epsilon$. Indeed, with the Pell number first, this is $(C-2B)^2-2B^2$. On the inert side $B=P_k$ and $C-2B=\pm A_k$. On the split side $B=P_{k\pm1}$ and $C-2B=-A_{k\pm1}$ for $k+1$, or $A_{k-1}$ for $k-1$. The signs disappear on squaring. Thus with the Pell number first,
$$
 Q=2BC+R(B,C)=B^2+(C-B)^2 .
$$
In particular the other component has square at most $2Q$. The discriminant of $R$ is 8, so $R$ cannot vanish on a nonzero integer pair.

Since $mt\equiv\epsilon\bmod B$, the two gcds in the theorem agree. Put
$$
 d=B/L,\quad X=(\sigma m-1)/L,\quad Y=(\epsilon\sigma t-1)/L,\quad
 U=2\epsilon d^2,\quad V=XY .
$$
The useful feature is the exact error in just one coordinate,
$$
 L^2U=2\epsilon B^2,\qquad L^2V=2\epsilon BC-D .
$$
Substitution in the form gives
$$
 L^4 R(U,V)=4\epsilon B^2+4\epsilon B(2B-bC)D+bD^2. \tag{4}
$$
Here $U\ne0$ gives $|R(U,V)|\ge1$. Also $|B(2B-bC)|\le3Q$. For $b=1$ use $B\le\sqrt Q$ and $|2B-C|\le\sqrt{2Q}$. For $b=2$ use $B\le\sqrt{2Q}$ and $|B-C|\le\sqrt Q$ by reversing the displayed sum of squares.

Each prime factor is at least $2n-1$ by the order of $-\delta$, and $n\ge17$ in a genuine pair. Thus $30\le m\le t$ and $|D|\le m+t+2\le Q$. The triangle inequality in (4) proves the first bound. Now $L\le m+1$ and
$$
 (8+14|D|)L\le(8+14(m+t+2))(m+1)
 \le(28t+36)(m+1)<32mt .
$$
This proves the second. $\square$

[The Lean theorem](TwinBlocks.lean) proves (1) from the two quadratic identities, the component and sign assumptions, the factor size conditions and the two divisibilities $L\mid B$, $L\mid\sigma m-1$. The Pell interpretation and the order consequences are written proofs.
