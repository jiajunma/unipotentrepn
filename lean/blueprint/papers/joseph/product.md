# Multiplication, adjoints and trace in H1

[Counting §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H1](hecke.md#h1-the-finite-hecke-calculation) ·
[The regular operators](coxeter.md) ·
[#853](https://github.com/jiajunma/unipotentrepn/issues/853)

Use the same notation as in the operator calculation. Write $e=e_1$.
No finiteness or irreducibility restriction on the Coxeter system is
needed. Every vector has finite support. One induction principle will
be useful throughout. A property of vectors holds everywhere if it
holds at $e$, is closed under each $L_i$, and is stable under zero,
sums and scalar multiples. Indeed, a reduced word acting on $e$ gives
its basis vector. Induction on lists, including the empty word, then
gives the property on the basis, and finite linear combinations finish
the argument.

## The algebra

Define $A(e_w)$ to be the endomorphism of a reduced left word for $w$,
and extend linearly. Define $f g=A(f)g$. This makes the product bilinear.
Each $A(e_w)$ commutes with all right simple operators. The same holds
for $A(f)$ by linearity. Evaluation at $e$ sends $A(e_w)$ to $e_w$,
hence $A(f)e=f$. The operator $A(e)$ is the identity by the empty word.
Two operators commuting with all right simple operators agree if they
agree on $e$, by the right cyclicity proved in the operator calculation.

Both $A(fg)$ and $A(f)A(g)$ commute with every right simple operator.
At $e$ both give $fg$. Thus the operators are equal and evaluating
on a third vector proves associativity. The same comparison gives
$A(L_i f)=L_i A(f)$ since both sides take $e$ to $L_i f$. In particular
$A(e_{s_i})=L_i$ because $L_i e=e_{s_i}$. On the right
$A(f)e_{s_i}=A(f)R_i e=R_i A(f)e=R_i f$. This proves both simple
rules and yields $A(f)R_i g=R_i(fg)$ directly.

## Inversion and bar

Let $I e_w=e_{w^{-1}}$. Twice applying $I$ fixes every basis vector,
hence the entire module. Fix $g$. At $f=e$ the identity
$I(fg)=I(g)I(f)$ follows from the two unit laws and $I e=e$. If it
holds at $f$, then
$$
 I((L_i f)g)=I(L_i(fg))=R_i(I(g)I(f))=I(g)(R_i I(f))=I(g)I(L_i f).
$$
Linearity in $f$ gives the result by the preceding induction. For the
semilinear bar the unit again works. Replace $L_i$ on both barred
vectors by $L_i^{-1}=L_i-a$. The identity
$((L_i-a)f)g=(L_i-a)(fg)$ follows by bilinearity. This proves the
induction step for $\overline{fg}=\bar f\bar g$. The additive and scalar
steps follow since both sides are additive and apply the same inversion
to scalars.

## The bilinear form

Define $B(e_x,g)=g_x$ and extend linearly in the first variable.
Evaluation is linear in the second variable. In particular the standard
basis is orthonormal. The resulting bilinear form is symmetric by
interchanging two basis vectors and expanding finite sums. Inversion
is self-adjoint because $x^{-1}=y$ if and only if $x=y^{-1}$.
For a simple operator $L_i$, the two expressions
$B(L_i e_x,g)$ and $B(e_x,L_i g)$ both equal
$g_{s_i x}+\mathbf{1}_{\ell(s_i x)<\ell(x)}a g_x$ by the column
and coefficient formulas. Extend by linearity. Since $I L_i=R_i I$,
self-adjointness of $I$ and $I^2=1$ give the right adjoint identity too.

Write $\tau(f)=f_1$. At $f=e$ one has $\tau(I(f)g)=B(f,g)$.
For $L_i f$ on the left this becomes
$\tau((R_i I(f))g)=\tau(I(f)(L_i g))$ by the two simple rules
and associativity. The induction hypothesis and left adjoint identity
give $B(f,L_i g)=B(L_i f,g)$. Extend by linearity. Consequently
$\tau(fg)=B(I(f),g)=B(I(g),f)=\tau(gf)$ by symmetry and
self-adjointness of inversion. This proves the trace formula in the
normalization of H1. Construction of the bar-fixed canonical basis
requires an additional triangular argument.
