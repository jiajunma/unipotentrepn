# A column supported on the specified left span

[Counting v4, (3.17)–(3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The support comparison #872](https://github.com/jiajunma/unipotentrepn/issues/872) ·
[The intrinsic lift](generated-lift.md) ·
[The trace formula](subgroup-lift.md)

## Multiplication by a group algebra element

Let $G$ be finite. Write $S$ for a complex representation on a
finite-dimensional space $M$, and also for its action on the group
algebra. Write $\mathcal L_S$ for the normalized matrix lift and
$[g]$ for the singleton at $g$ of weight one. For any $a,b\in\mathbf C G$ and
$B\in\operatorname{End}(M)$ the following two-sided identity holds.
$$
       a\mathcal L_S(B)b=\mathcal L_S(S(a)B S(b)).
$$
The normalized trace formula shows additivity and complex
homogeneity of the lift. For fixed $B$ the displayed expressions
are linear in each of the other two variables separately, by
distributivity, compatibility of scalar multiplication with
products and linearity of the algebra action. Consequently it
suffices to evaluate on a pair of basis singletons. Left translation
sends the input to $S(g)B$, and right translation then gives
$S(g)B S(h)$. This proves the identity, including the case in which
one or both arguments are zero. Taking $a=1$ recovers the right
product used below. Simplicity is unnecessary.

Define $I_c$ to be the complex span of the individual translates
$[g]c$. Right multiplication by $c$ is a linear map. Its range is
the image of the whole algebra, which the unit singletons span.
The image of that span is the span of the images, precisely $I_c$.
This identifies the principal left ideal without any choice of
representatives and works for arbitrary groups.

## One column

Write $w p$ for the linear map $x\mapsto p(x)w$, using the
complex linear dual. Put $L_p(w)=\mathcal L_S(w p)$. Its coefficient
at $g$ is
$$
     \frac{\dim M}{|G|}\,p(S(g^{-1})w)
$$
by the rectangular trace formula. The left translation law gives
$[g]L_p(w)=L_p(S(g)w)$, and the right law gives
$L_p(w)[g]=L_{pS(g)}(w)$. The map in $w$ is complex linear
by pointwise addition and scalar multiplication of the rank-one maps.

Now let $v\ne0$ and suppose $S(c)=v p$. Choose $\ell$ in the
dual with $\ell(v)=1$ by extending a linear functional on the
line of $v$. For any $w$ the product $(w\ell)(v p)$ is $w p$,
so
$$
      L_\ell(w)c=L_p(w)\in I_c .
$$
The product is the same for every normalized $\ell$. If $S$ is
simple, the matrix lift acts by its input, so $S(L_\ell(w))v=w$.
These claims allow $p=0$, $w=0$, $G$ trivial, dimension one and
a nontrivial kernel of $S$.

## The ambient action

Let $i:M\to V$ intertwine $S$ and another representation $P$,
and suppose $P(c)$ sends $x$ to $\tilde p(x)i(v)$.
Regard $i$ as a linear map of group algebra modules via
the canonical equivalence of intertwining maps with module maps.
Scalar compatibility for that map applied to $c$ at $w$ gives
$i(S(c)w)=P(c)i(w)$, and the same compatibility applies to the
multiplier of the principal column. Apply the product formula on $M$ and
act in $P$. First apply $c$ to $x$, then apply $L_\ell(w)$.
Moving this action through $i$ gives $\tilde p(x)i(w)$.
For an inclusion the restriction of $\tilde p$ through $i$ equals
$p$, since $i(v)$ is nonzero. Conversely if only the ambient
action and injectivity are given, restrict to obtain
$S(c)=v(\tilde p i)$ directly. No splitting of $V$ has been used.

## A finite list of rows

For each index $j$ let $c_j$ act on $V$ by $i(v_j)\tilde p_j$
with $i$ injective and $v_j\ne0$. Suppose $q:V\to U$ is expressed as
$\sum_j u_j\tilde p_j$. For $T:U\to M$, the map $Tqi$ is
$\sum_j T(u_j)(\tilde p_j i)$ by evaluation on each vector.
Thus the intrinsic lift $\mathcal L_S(Tqi)$ equals the sum of
the columns $L_{\tilde p_j i}(T(u_j))$ by linearity.
Each belongs to its own $I_{c_j}$ and acts on $V$ by
$i(T(u_j))\tilde p_j$. The sum belongs to the sum of the left
ideals and acts by $iTq$. This includes an empty index set,
in which case the hypothesis forces $q=0$.

For a subgroup map $\varphi:H\to G$ let $A$ act on $U$ and let
$q$ intertwine the restriction of $P$ with $A$. The right
translation by $[\varphi(h^{-1})]$ changes $Tqi$ into
$TqiS(\varphi(h^{-1}))=TA(h^{-1})qi$.
Left multiplication by $[k]$ changes this map to
$S(k)TA(h^{-1})qi$. The two translation laws therefore hold
in the group algebra before any quotient. In the generated
constituent setting the [intrinsic identity](generated-lift.md)
identifies this element with the coset assembly. Identifying the
actual basal rows and the first polynomial quotient of (3.19)
requires further input in [#721](https://github.com/jiajunma/unipotentrepn/issues/721).

The [common kernel test](common-kernel.md) characterizes support in the sum of the left spans and gives the minimum number of labels under split coordinate hypotheses.
