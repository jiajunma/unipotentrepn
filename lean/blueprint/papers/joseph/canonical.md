# The bar-fixed basis in H1

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H1](hecke.md#h1-the-finite-hecke-calculation) · [Operators](coxeter.md) ·
[Products](product.md) · [#854](https://github.com/jiajunma/unipotentrepn/issues/854)

Let $(W,S)$ be any Coxeter system. Work over $\mathbb Z[v,v^{-1}]$ in
the regular module with standard vectors $H_y$, finite supports and the
involution of H1. Write $[n]p$ for the coefficient of $v^n$ in $p$.
A strict coefficient means $[n]p=0$ for every $n\le 0$. This condition
is on exponents. No sign condition is imposed on integers. A column
for $y$ is fixed by bar, supported on $z\le y$ in strong Bruhat order,
with coefficient one at $y$ and strict coefficients everywhere else.

## Uniqueness and the basis property

Bar of $H_x$ has support below $x$ and diagonal one. The expansion
of any vector as a finite sum of scalar multiples of the $H_x$ and
semilinearity show that, at an index $z$ of maximum length in its
support, the new coefficient is the variable inversion of the old one.
Indeed a contribution from $x\ne z$ requires $z<x$, hence strictly
greater length for $x$. The difference of two columns for $y$ is fixed
by bar, including when $W$ is infinite. If nonzero, take an index
of maximum length in its finite support. The difference coefficient
is strict, including at $y$ where it is zero. A strict coefficient
fixed by inversion vanishes, since its positive coefficients are its
negative coefficients. This contradicts the choice of the index.

Once columns exist, their linear independence follows by the same
maximum length argument applied to a nonempty support of relation
coefficients. At a maximal length index the coefficient of the
combination is the corresponding relation coefficient, by the
diagonal and support conditions. They span by induction on length.
Subtract the column from $H_y$ and expand the difference on its finite
support. Every surviving index is strictly below $y$ and has smaller
length. Each standard vector therefore belongs to the span. Expanding
an arbitrary vector in standard vectors proves spanning.

## A simple step

Write $s$ for a simple reflection. Put $D_s=L_s+v$ with $L_s$ the
left standard action. The bar of this operator on a vector is its
action on the bar of that vector, since the inverse generator is
$L_s-v^{-1}+v$. For every $f$ its coefficient at $z$ is
$$
 (D_s f)_z=f_{sz}+
 \begin{cases}
 v^{-1}f_z&sz<z,\\
 v f_z&z<sz.
 \end{cases}
$$
This follows from the simple row formula. The two cases exhaust the
domain since left multiplication by $s$ changes length by one.

Suppose $x<s x=y$ and $f$ is a column for $x$. If $z\le x$ then
$z\le y$. If $s z\le x$ then $z\le y$ by the monotonicity of the
longer choice under a simple ascent. These two implications give
support of $D_s f$ below $y$. At $y$ the expression equals one
since $s y=x$ and $f_y=0$. For $z\ne y$ the first term is strict,
since $s z\ne x$. In the ascent case the second term has zero
coefficients in exponents $\le 0$, even when $z=x$. In the descent
case $z\ne x$, so $f_z$ is strict. The shift by $v^{-1}$ creates
no negative exponent and has constant coefficient $[1] f_z$. If
$z\not\le x$ this number is zero.

## Construction and the ascent formula

Induct on the length of the desired index $y$. The unit vector is a
column for the identity, which also treats the system with no simple
reflections. Otherwise choose a left descent $s$ and let $x=s y$.
All columns $C_z$ with $\ell(z)<\ell(y)$ exist by induction, so in
particular $f=C_x$ is available. Put
$$
 E_s(x)=\{z\le x:\ell(s z)<\ell(z)\},\qquad
 U=\sum_{z\in E_s(x)} ([1]f_z) C_z .
$$
The lower set is finite even for an infinite Coxeter group. It does
not contribute $x$ because $s$ is an ascent there. Every index used
has smaller length than $y$. The coefficients multiplying the columns
are integers and hence are fixed by bar. Thus $U$ is bar-fixed and
supported below $x$. Its negative coefficients vanish at every index.
At any $z$ the constant coefficient of $U_z$ is $[1]f_z$ if
$z\in E_s(x)$ and zero otherwise, since only the diagonal of each
column contributes. This is precisely the constant term to remove
away from $y$. Therefore $D_s f-U$ is a column for $y$, which proves
existence and gives the left ascent formula by uniqueness. At $x=1$
the sum is empty, so $C_s=H_s+vH_1$. Thus $D_s$ is left multiplication
by $C_s$.

## Descent and inversion

The quadratic relation for $L_s$ gives $D_s^2=(v+v^{-1})D_s$.
For a descent at $y$ write $x=s y$ and use the ascent expression
$C_y=D_s C_x-U$. Every column in $U$ has the same descent and smaller
length than $y$. By induction on length $D_s U=(v+v^{-1})U$. Applying
$D_s$ to the expression for $C_y$ now yields the left descent formula.

The linear inversion of indices $I$ commutes with bar. On $H_w$ this
follows by reversing a reduced product of simple generators, since
both operations take a simple generator to the same result in either
order. Equivalently, induct using the identity, left simple steps,
zero, sum and scalar multiplication, moving a step to the right by
$I$ and using multiplicativity of bar on the right. Inversion preserves
length and Bruhat order. The latter follows by conjugating the reflection
in an edge and using length preservation, then inverting twice.
Hence $I C_y=C_{y^{-1}}$ by uniqueness. Apply $I$ to the left formulas
at $x^{-1}$. It reverses products, fixes $C_s$ and takes $z$ to $z^{-1}$
in the finite sum. This bijection takes the left descent condition to
the right descent condition, preserving the corresponding coefficient
$[1]$. This gives both lines of (H), including empty correction sums.

The construction concerns the algebraic H1 operators. A geometric
identification of the integral system, the comparison with projectives
and the sign action on cells require further proofs.
