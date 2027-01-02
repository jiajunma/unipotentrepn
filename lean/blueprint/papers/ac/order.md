# Finding the pole from the dual rows

[AC companion](README.md) · [#385](https://github.com/jiajunma/unipotentrepn/issues/385) · [Shifted trace](shift.md) · [JAMS Definition 4.5 and Lemma 4.6](https://doi.org/10.1090/jams/1082) · [Ordinary and metaplectic duals](https://arxiv.org/pdf/2010.16089)

Use the column algorithms of the project, independent of any identification with an annihilator variety. Let $\check\lambda$ be an allowed dual partition, $\lambda$ its half-neutral parameter, $\mathcal O$ the prescribed dual shape in the **representation** algebra and $N$ the number of positive roots. Write
$$
 D_* = N-\tfrac12\dim\mathcal O
      =\tfrac12\bigl(\dim\mathfrak g_x-\operatorname{rank}\mathfrak g\bigr),
 \qquad x\in\mathcal O .
$$
The rank on the right is the Cartan dimension. The second equality follows from the root count in Z2. Here we prove that a shift of [I186](../lifts/inserted-trace.md) or [Q3](shift.md#q3-algebraic-shifts-and-phases) has order at most $D_*-N$ under dilation. Only that inequality is needed. A proof that no shift has a larger pole would be extra work.

## L1. Phase choice and a nonzero coefficient

The Weyl denominator in Z3 has order exactly $N$ after **every** root-trivial phase and arbitrary translation. Each factor $1-e^{-\alpha(h)}$ gives $t\alpha(u)$ at first order and $e^\rho$ contributes a nonzero constant. We therefore need a nonzero coefficient of degree at most $D_*$ in $t$ on the numerator side of the divided identity. Use the determinants in [Z4](trace.md#z4-singular-rows-and-an-optional-center-check) and their confluent rows.

Choose $\xi_j=s_j$ for the ordinary groups, including the linear group. Choose $\xi_j=i s_j$ for $M$, the metaplectic convention on a symplectic Lie algebra. Here $s_j$ are independent signs. In the skew cases proceed as follows.

1. Group the positive magnitudes $r$ by whether $r$ is an integer or a half-odd-integer. Include the zero rows with the integers. Changing the sign $s_j$ multiplies the entry in column $j$ by $s_j$ exactly for a half-odd-integral row, since $2r$ is odd. In the determinant the coefficient of $\prod_{j\in T}s_j$ with $|T|$ the number of such rows is, up to a sign, the product of the corresponding minor on $T$ and the complementary integer minor. This follows by expanding in permutations. Different subsets give independent functions on the sign cube by averaging products of signs. We may therefore work with **one fixed** allocation of columns to the two kinds. The same reasoning applies to a sum of two determinants.
2. Within either kind write $\sigma=1$ for a base sinh row, $\sigma=0$ for a base cosh row. On the ordinary side use $\sigma=1$ for $B,C$ and $\sigma=0$ for the cosh determinant in $D$. For $M$ use $\sigma=1$ on integers and $\sigma=0$ on half-odd-integers. Indeed multiplying the positive and negative exponentials by $i^{2r}$ and $i^{-2r}$ keeps their relative sign for integer $r$ and reverses it for the other kind. A common nonzero scalar per row has no effect. Write $g_0=\cosh$ and $g_1=\sinh$.
3. For a nonzero magnitude $r$ of multiplicity $m_r$ the row with derivative order $k=0,\ldots,m_r-1$ has entries
   $$
     (a_j+t u_j)^k g_{p_k}(t r u_j),\qquad
     p_k=(\sigma+k)\bmod 2 .
   $$
   A zero row has $k=\sigma+2i$ for $0\le i<z$, where $z$ is the number of zero parameters in the skew Cartan. Its entries are $(a_j+t u_j)^k$, so it fits the expression with $r=0$ and $p_k=0$. Only the cosh determinant survives in type $D$ when $z>0$.
4. Take the highest possible total degree in the independent translations $a_j$, namely the sum of all the row orders $k$. Partition the allocated columns into sets $T_k$ of sizes
   $$
    d_k=\#\{r>0:m_r>k\}
          +[\,\text{there is a zero row of order }k\,].
   $$
   The first count is **within the current kind**. Extract the monomial $\prod_k\prod_{j\in T_k}a_j^k$. The remaining coefficient is, up to nonzero scalars and permutation signs, the product over $k$ of determinants with entries $g_{p_k}(t r u_j)$, one distinct magnitude per row, $j\in T_k$. Indeed a permutation contributes to that monomial exactly when it assigns each row to a column of the same order. The prescribed total degree forces the highest translation term in every row.

In a group of size $d_k$ abbreviate $p=p_k$ and $d=d_k$. Expand the rows in powers $p,p+2,\ldots$ of $t$. Repetition of an exponent gives proportional rows. For the first distinct orders the determinant coefficient is
$$
 \frac{\det(r_i^{p+2l})_{i,l}\ \det(u_j^{p+2l})_{l,j}}
      {\prod_{l=0}^{d-1}(p+2l)!},
 \qquad 0\le l<d.
$$
Each is a Vandermonde in squares times the product of the entries to the power $p$. They are nonzero because magnitudes are distinct, zero occurs only for $p=0$, and the $u_j$ are independent. The order is $d(d-1+p)$. Consequently a nonzero coefficient occurs at
$$
 D=\sum_{\text{two kinds}}\sum_{k\ge0}d_k(d_k-1+p_k).
 \tag{L}
$$

When $D$ denotes the Lie type and $z=0$, the other determinant uses the opposite parity at **every** $k$. For the same monomial and sign allocation its coefficient as a series has opposite parity in every $u_j$ from the first determinant. Thus it cannot cancel the exhibited coefficient, for either sign of the last parameter. At rank zero take one empty determinant. For a direct choice argument [I184–185](../lifts/confluent-trace.md) prescribe a single monomial in the $u_j$ and prove existence on the grid from zero to the largest row order in each translation variable. The coefficient is taken at degree (L) even if earlier coefficients survive. This proves the required existence once we identify (L) with $D_*$.

## L2. Column dimensions with the paper's normalization

For a nilpotent skew matrix with columns $c_j$ set $o=\sum_j(-1)^{j+1}c_j$, the number of odd rows. Then
$$
 2\dim\mathfrak g_x=\sum_j c_j^2-\epsilon o,\qquad
 4D_*=\sum_j c_j^2-\epsilon o-2n ,
 \tag{L2}
$$
where $n$ is the Lie rank, $\epsilon=1$ for orthogonal and $-1$ for symplectic. To prove this count all commuting endomorphisms by [G1](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces). From a chain of length $l$ to one of length $b$ there are $\min(l,b)$ choices of free coefficients. Summing over pairs gives $\sum c_j^2$. The bilinear adjoint is an involution on that space. Blocks between distinct lengths are exchanged, of trace zero. On length $l$ the basis of chain powers $x^i$, $0\le i<l$, gives adjoint $(-1)^i$ times the adjoint for $\beta_l$ on multiplicity matrices. That last adjoint has trace $\epsilon(-1)^{l-1}\dim M_l$, as one sees on identifying matrices by the form with tensors and taking the signed factor swap. The sum over $i$ vanishes for even $l$ and leaves $\epsilon\dim M_l$ for odd $l$. The negative eigenspace is $\mathfrak g_x$, proving (L2). The alternating signs agree with [`MixedBound.cost`](../../../CombUnipotent/Theory/MixedBoundColumnsCost.lean). For $\mathfrak{gl}_n$ just retain $\dim\mathfrak g_x=\sum c_j^2$.

## L3. Good parity

Every dual row of length $l$ contributes the list
$$
 (l-1)/2,\ (l-3)/2,\ \ldots,\ (1-l)/2
$$
on the defining space. This is the half-neutral weight calculation of [#82](https://github.com/jiajunma/unipotentrepn/issues/82). It can also be read from a single chain by the symmetric power model in D1. In the skew Cartan take all the positive entries and half the zero multiplicity rounded down. In the next table $B,M$ have dual rows $2a_i$, while $C,D$ have dual rows $2a_i+1$. Indices $i$ start at one, in decreasing row order. The starred cases use the same **complex** table as their unstarred counterparts. The $B$ target is odd orthogonal, including the single line when the list is empty. There are $2z+1$ rows in $C$ and $2z$ in $D$.

For nonzero magnitudes the number having multiplicity at least $i$ is precisely $a_i$, since the positive lists are nested in this order. Add the zero row of the appropriate order in L1. This gives the full calculation of (L) with $k=i-1$. Values outside the list contribute zero.

| Type | $\sigma$ | $d_{i-1}$ | Contribution for odd $i$ | Contribution for even $i$ |
|---|---:|---|---|---|
| $B$ | $1$ | $a_i$ | $a_i^2$ | $a_i(a_i-1)$ |
| $M$ | $0$ | $a_i$ | $a_i(a_i-1)$ | $a_i^2$ |
| $C$ | $1$ | $a_i+[i\text{ even}]$ | $a_i^2$ | $a_i(a_i+1)$ |
| $D$ | $0$ | $a_i+[i\text{ odd}]$ | $a_i(a_i+1)$ | $a_i^2$ |

Here and below the zero count for $C,D$ refers to the good part. The bad half adds zeros in the other two types in L4.

To check the table against the [column algorithm](../../../CombUnipotent/Orbit/BV.lean), use the first-column and pair rules of [H2](histories.md#h2-checking-the-shapes). The following subtraction verifies (L2) without any representation-theoretic dimension input. Each pair starts with the positive linear sign in the alternating sum in (L2), since in orthogonal type the first column was removed. Put $R(c,d)=c^2+c+d^2-d$.

* For a pair $(2a,2b)$ the output $(c,d)$ is $(2a,2a)$ if $a=b$, or $(2a-1,2b+1)$ if $a>b$. Direct expansion gives
  $$
   R(c,d)-2(a+b)=4(a(a-1)+b^2).
  $$
  This also covers a last positive even row against zero. These pairs start at an even index in $B$ and an odd index in $M$.
* For a pair $(2a+1,2b+1)$ the output is $(2a+1,2a+1)$ if $a=b$, or $(2a,2b+2)$ if $a>b$. In both cases
  $$
   R(c,d)-2(a+b+1)=4(a^2+b(b+1)).
  $$
  These pairs start at an odd index in $C$ and an even index in $D$.
* A final single odd row gives $2a$ in the positive linear slot, including zero, hence $(2a)^2+2a-2a=4a^2$. In type $B$ the initial unpaired column is $2a+1$, giving $(2a+1)^2-(2a+1)-2a=4a^2$ in the negative slot. Use $a=0$ for the empty list. In nonempty $D$ it is $2a+2$, contributing $(2a+2)^2-(2a+2)-2(a+1)=4a(a+1)$. Empty $D$ contributes zero.

The subtractions consume exactly $2n$. Indeed $n=\sum a_i$ in $B,M$ and $n=\sum a_i+z$ in $C,D$. This proves $D=D_*$ in good parity.

## L4. All mixed rows and the general linear algebra

In the skew cases each bad row occurs in a pair. Write $b_i$ for the half bad list in decreasing order, so a row of size $b_i$ is used twice. By [the mixed column identity](../../../CombUnipotent/Orbit/BVFull.lean) the columns for the whole dual are obtained by adjoining $b_i,b_i$ to the good columns and sorting. The adjacent identical columns add $2b_i^2$ to the quadratic sum, leave the alternating sum unchanged and increase $n$ by $b_i$. Thus each pair adds $\binom{b_i}{2}$ to $D_*$.

The bad parameters are of the other kind in L1. They can therefore be counted independently.

* In $C,D$ the bad rows are $b_i=2a_i$. The positive lists with half-odd-integral entries occur twice and have no zeros. In this kind $d_{2i-2}=d_{2i-1}=a_i$. The two parities in (L) are opposite, giving $a_i^2+a_i(a_i-1)=\binom{2a_i}{2}$.
* In $B,M$ the bad rows are $b_i=2a_i+1$. The positive integral lists occur twice, and each pair adds one zero to the Cartan. Both types have $\sigma=1$ on integers, including $M$ after the chosen phase. Thus $d_{2i-2}=a_i$, $d_{2i-1}=a_i+1$, and the contribution is $a_i^2+a_i(a_i+1)=\binom{2a_i+1}{2}$.

The argument for $D$ also covers an empty good part with only even dual rows. There the two determinants have different column parities as in L1. The proof retains both possible extensions through the ordinary center.

For the general linear algebra take **all** entries of the row lists, with their signs. The prescribed column powers and finite translation grid of [I184–185](../lifts/confluent-trace.md) also apply here. Again separate integers and half-odd-integers by the sign cube. Within each kind the lists are nested. For order $k$ the number of distinct entries with multiplicity greater than $k$ is the length of row $k+1$ of that kind. The highest translation monomial leaves a determinant of $\exp(t r u_j)$ for those distinct signed $r$. Its first distinct orders are $0,\ldots,d_k-1$ and the same Vandermonde computation uses the entries themselves, giving order $\binom{d_k}{2}$. Summing gives $\sum_i\binom{l_i}{2}$ for the original dual row lengths $l_i$. The prescribed transpose has columns $l_i$, so this is $(\dim\mathfrak g_x-n)/2$ by L2. This calculation permits arbitrary linear partitions without a parity condition.

## L5. Conclusion and numerical checks

Combining L1–L4 with [I186–190](../lifts/inserted-trace.md) or [Q4](shift.md#q4-dilation-and-the-leading-vector), for every proper two-sided $J$ of either kind in [Z1](trace.md#z1-central-projection-and-the-correct-ideal) we obtain
$$
 \dim V(\operatorname{gr}J)\ \ge\ 2d\ \ge\ 2(N-D_*)=\dim\mathcal O .
 \tag{L5}
$$
This is a one-sided estimate. It uses the **diagram** of the dual and does not use the ideal identity of Lemma 4.6. It applies in particular to one individual extension over the full center and to the largest stable ideal over the invariant character.

1. In $C$ take dual rows $(5,3,1)$. Then $\lambda=(2,1,1,0)$, $(d_0,d_1)=(2,2)$ and $D=4+2=6$. The output columns are $(4,4)$, giving centralizer dimension $16$. As $N=16$, the pole bound gives orbit dimension $20$. This tests a zero row in the same group as the first derivative $k=1$.
2. In $B$ and $M$ take the same dual row $(4)$. The Cartan list is $(3/2,1/2)$. The ordinary choice gives $D=4$ and the metaplectic choice gives $D=2$. The former target has columns $(5)$ and the latter $(3,1)$. Keeping the phase $1$ in the metaplectic calculation would miss the required lower bound.
3. In $D$ take $(2,2)$. The two nonzero equal magnitudes give the two orders $0,1$ with one column each. The isolated coefficients of the two determinants use opposite individual $u$ parities. One gets $D=1$ for either orientation, so the orbit dimension is $2$. The zero algebra gives empty products and the inequality $0\ge0$.
4. In $C$ take $(5,4,4,3,2,2,1)$. The good contribution of the first example is increased by $6+1$, giving $D=13$. The merged columns are $(4,4,4,4,2,2)$. The rank is $10$, the centralizer dimension $36$ and the orbit dimension $174=2(100-13)$.
5. A general linear dual row $(n)$ gives $D=\binom n2=N$ and the zero orbit. A list of $n$ ones has $D=0$ and gives the regular orbit. At $(2,1)$ the two phase groups have sizes two and one, giving $D=1$ and dimension four.

For [#385](https://github.com/jiajunma/unipotentrepn/issues/385) suggested declarations are `BMSZ.Theory.CentralTrace.confluent_rows`, `nonzero_minor` and `half_neutral_order`. The group determinant proof can extract just one monomial and one $t$-coefficient. It requires neither a description of all zero coefficients nor a regular-parameter hypothesis.
