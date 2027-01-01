# Signed inversion for the canonical columns

[H11](lefschetz.md#h11-the-sign-and-the-order) ·
[H1](canonical.md) ·
[Longest element](coxeter.md) ·
[Inversion](https://github.com/jiajunma/unipotentrepn/issues/855) ·
[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23)

We prove the finite matrix calculation in H11 directly from the two
length cases of H1. It gives the signed inverse transpose before
specialization. The interpretation by projectives in H10 and the
identification of irreducible types in C-3.21 remain separate.

## The signed pairing

Let $W$ be any finite Coxeter group, $b$ its longest element and
$A=\mathbf Z[v,v^{-1}]$. Use the H1 convention $d=v^{-1}-v$.
Write $e_z=(-1)^{\ell z}$ and $L=L_s$ for left multiplication by
$H_s$. Let the coefficient involution be $\iota$. Define
$$
      F(f,g)=\sum_{z\in W} e_z f(zb)g(z).
$$
This is bilinear by distributivity of finite sums. For the standard
vector $H_1$ in the second slot the result is $f(b)$. The same top
entry of $\overline f$ is $\iota(f(b))$. Indeed expand by standard
vectors. All vectors other than $H_b$ have strictly smaller length,
by the equality case of the longest-element bound, so their bar has
zero entry there. The bar of $H_b$ has coefficient one there.
The computation remains valid when $f(b)=0$.

We claim
$$
       F(Lf,g)+F(f,Lg)=dF(f,g).
$$
Use the row formula $(Lf)(w)=f(sw)+[sw<w]d f(w)$. In the first
off-diagonal sum substitute $z\mapsto sz$. This involution reverses
the sign $e_z$, since length changes by one. Its terms cancel the
second off-diagonal sum. Exactly one of $szb<zb$ and $sz<z$ holds
because $\ell(wb)+\ell(w)=\ell(b)$ and the lengths differ by one.
The two diagonal sums therefore contribute the right hand side.
This also gives $F(f,(L-d)g)=-F(Lf,g)$ and
$F((L-d)f,g)=-F(f,Lg)$.

## The bar identity

For all regular vectors we have
$$
       F(\overline f,\overline g)=\iota(F(f,g)).
$$
Induct on the regular module in the second variable, keeping $f$
arbitrary. Zero, addition and scalars follow from bilinearity and
semilinearity. The standard vector at the identity was handled by the
top-entry calculation. For the left simple step use
$\overline{Lg}=(L-d)\overline g$ and
$\overline{(L-d)f}=L\overline f$, the latter because $\iota(d)=-d$.
The left hand side at $Lg$ becomes
$-F(L\overline f,\overline g)$, hence
$-\iota(F((L-d)f,g))=\iota(F(f,Lg))$.
Generation by left simple operators is the regular induction theorem
from [the product calculation](product.md). The argument also covers
the empty simple system.

## Inversion before specialization

Write $h_{z,x}=C_x(z)$. At $C_y,C_t$ the value of $F$ is fixed by
$\iota$. The only summand with two diagonal coefficients occurs when
$z=t$ and $y=tb$, in which case the term is $e_t$. Subtract this
contribution. Each remaining term has strictly positive powers.
Indeed a column has no negative powers and only its diagonal can have
a constant term. In the convolution for an exponent $n\le0$ at least
one exponent is negative or both are zero, and the corresponding
product vanishes. Multiplication by $e_z$ preserves strict powers
because this scalar is $1$ or $-1$. Finite sums do as well.
The difference is still fixed by $\iota$, which exchanges positive
and negative exponents, so every coefficient vanishes. We obtain
$F(C_y,C_t)=e_t[y=tb]$.

Apply this result to the inverse indices and substitute $z^{-1}$
for $z$. Length is unchanged by inversion, $b^{-1}=b$, and H1 gives
$h_{z^{-1},x^{-1}}=h_{z,x}$. Thus in the indexing of H11
$$
        \sum_z e_z h_{bz,y}h_{z,t}=e_t[y=bt].
$$

## Formula (I)

Use $t=bu$ and substitute $z=bx$. The longest element is an
involution and $e_{bx}e_{bu}=e_xe_u$ by complementary lengths.
Multiplying by $e_{bu}$ cancels the sign on the right, since its
square is one. Apply the homomorphism $A\to\mathbf Z$ taking $v$ to
one. The column with entries
$c_u(x)=(-1)^{\ell u+\ell x} h_{bx,bu}(1)$ therefore has ordinary
dot product $[y=u]$ with the column $h_{x,y}(1)$. Integral equality
can be mapped to any commutative ring, in particular to the complex
numbers. This proof requires no identification of these columns with
objects in a highest weight category.
