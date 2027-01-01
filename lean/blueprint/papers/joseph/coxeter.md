# Equal-parameter operators for H1 and the change of Coxeter system

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H1](hecke.md) · [F3](../counting/conventions.md#f3-change-of-basis-from-the-coxeter-system) ·
[#846](https://github.com/jiajunma/unipotentrepn/issues/846) ·
[#847](https://github.com/jiajunma/unipotentrepn/issues/847) ·
[#849](https://github.com/jiajunma/unipotentrepn/issues/849)

## The order and the two longest-element tests

Let $(W,S)$ be any Coxeter system, with simple generators indexed by $B$,
and write $\ell$ for the word length. Use the actual reflection predicate
of this system. A step $x\to y$ means
$\ell(x)<\ell(y)$ and $y=tx$ for some reflection $t$.
Both the [OpenAI model](../../../CombUnipotent/KazhdanLusztig/Model.lean)
and the [Tau Ceti model](../../../CombUnipotent/TauCeti/GroupTheory/Coxeter/Bruhat/Basic.lean)
use these three conditions. Move the length inequality inside the
existential, retaining the same witness $t$, to pass from the first to
the second. Project the inequality and use the same witness to go back.
The step relations agree by extensionality, so their reflexive transitive
closures agree, including the empty path. A reflection step may have a
length jump greater than one.

For finite $W$, maximize $\ell$ on the finite set
of all group elements. This set contains $1$. The
[longest-element criterion](../../../CombUnipotent/TauCeti/GroupTheory/Coxeter/LongestElement.lean)
identifies a maximizer $b$ by $\ell(ub)+\ell(u)=\ell(b)$ for all $u$.
The same result gives $b^{-1}=b$, the left-hand version of the length
identity, and uniqueness. The length identity reverses strict inequalities.
Conjugating the reflecting element by $b$ still gives a reflection, so
$x\to y$ implies $by\to bx$. Reversing a chain gives the forward
implication. Applying this with $by,bx$ and using $b^2=1$ gives the
converse. This proves $by\le bx$ exactly when $x\le y$ in the order above.
When the simple set is empty, $W=\{1\}$ and the test still applies.

## The coefficient and the two actions

Put $A=\mathbb Z[v,v^{-1}]$, $a=v^{-1}-v$ and $E=A^{(W)}$, with basis
$e_x$. Write $\sigma$ for inversion of the variable on $A$. It fixes
the integers, exchanges the two monomials, sends $a$ to $-a$, and has
square one. In the [operator model](../../../CombUnipotent/KazhdanLusztig/Hecke.lean)
specialize the coefficient in the normalized quadratic relation to $a$.
The left and right matrices then act by
$$
 L_i e_x=e_{s_i x}+[\ell(s_i x)<\ell(x)]a e_x,\qquad
 R_i e_x=e_{x s_i}+[\ell(x s_i)<\ell(x)]a e_x.
$$
Here brackets denote the indicator. The right action uses the same
coefficient on a descent. The normalized left action satisfies
$L_i^2=1+aL_i$. Subtract $aL_i$ on both sides to see that
$L_i-a$ is both a left and a right inverse of $L_i$.

The two actions commute. To check on $e_x$, if $s_i x=x s_j$ the
same length test occurs on both sides and the second multiplication
returns the index to $x$. Otherwise the descent test on the left is
unchanged after multiplication on the right, and conversely, by the
exchange condition. Expanding both products on the basis gives the
same four terms with the two middle terms interchanged. This is the
left-right commutation theorem of the operator model. A reduced word
acting on $e_1$ yields the basis element with that index, since each
suffix is reduced. All left products commute with every right product,
and every basis element is generated from $e_1$ by right multiplication.
Two reduced left products with the same index therefore agree on the
whole space. This argument includes the identity and never assumes that
the system is irreducible.

## The semilinear bar

Write $D_a$ for the **linear** map whose column at $w$ is
$H_{w^{-1}}^{-1}e_1$ in the regular representation, where $H_w$ is
the operator supplied by any reduced word. Let $J$ apply $\sigma$
coefficient by coefficient. The paper's bar is $D_aJ$. Indeed $J$
fixes each $e_w$, is additive and sends $c f$ to $\sigma(c)Jf$.
Expand on the basis to obtain $JL_i(a)=L_i(-a)J$. Since $J$ is its own
inverse, it also transports the inverse operators and their products.
It takes the column of $D_a$ at $w$ to that of $D_{-a}$. Additivity and
the scalar rule now give $JD_a=D_{-a}J$. The imported identities
$D_aD_{-a}=1$ and $D_aL_i(-a)=L_i(a)^{-1}D_a$
prove that the bar squares to one and intertwines each left generator
with its inverse. Its column at $y$ vanishes off $x\le y$ and has
coefficient one at $y$ by triangularity of the imported inverse columns.
No substitution into the alternative unnormalised quadratic relation is
needed for these assertions.

## Transport in F3

Let $\eta:W\to W'$ be a group isomorphism, with a bijection of indices
$f:B\to B'$ taking $s_i$ to $s'_{f(i)}$ under $\eta$. Induction on a
word shows that replacing each index by its image transports its product
by $\eta$. Apply this to a reduced expression of $x$ to get
$\ell'(\eta x)\le\ell(x)$. The inverse pair satisfies the same simple
generator identity. Applying the inequality there gives equality.
Since mapping a list preserves its length, reducedness is equivalent
on the two sides. Conjugates of simple generators go to conjugates of
simple generators and conversely. Thus the map carries the oriented
reflection steps in both directions, and so it carries their reflexive
transitive closures in both directions.

Extend $e_x\mapsto e'_{\eta x}$ linearly to an equivalence $U$ of the
free modules. For either action the formula on basis vectors above
has the same indicator on both sides by the length equality. The leading
term agrees by the homomorphism law and the simple generator identity.
Extending by linearity proves the two intertwining identities. They
extend to products by induction. Invertibility gives the corresponding
identities for inverse products. In particular $U$ identifies the
columns defining $D_a$, and the coefficient inversion commutes with
reindexing. Hence $U$ commutes with the semilinear bar.

The geometric identification of these simple generators for the
integral Weyl groups, the comparison with the projective calculation
and the identification of the specialized basis with the Jantzen
matrix require the further steps in F3. Bruhat order reversal alone
gives no comparison of two-sided cell preorders.

## Right inverses and the order of right multiplication

The linear equivalence $I$ sends $e_x$ to $e_{x^{-1}}$. On each basis
vector $IL_i=R_iI$. Indeed $(s_i x)^{-1}=x^{-1}s_i$, and invariance
of length under inversion identifies the two descent tests. Extend by
linearity. Applying this twice and using surjectivity of $I$ transfers
the quadratic relation to $R_i$. Hence $R_i-a$ is an inverse in both
orders. For a list $l$, compose its operators from left to right in
the endomorphism ring, so the last one acts first. Induction, with the
empty product acting as the identity, gives $IL_l=R_l I$. It follows
that reduced right products with the same word product agree. On $e_1$
their value is $e_{w^{-1}}$ for $w$ the product of the listed generators.
The inverse in this formula records the order of the action.

## The normalized polynomials in F3

Write $R_{x,y},P_{x,y}$ for the polynomials in the normalization of
[Model](../../../CombUnipotent/KazhdanLusztig/Model.lean). In this
paragraph $X$ is the polynomial variable. Pull back the target families
by sending $(x,y)$ to $(\eta x,\eta y)$. Diagonal and outside-order
values follow from the target identities and the equivalence of orders.
For a left descent $i$ of $y$, $f(i)$ is a left descent of $\eta y$.
The same equality of lengths transports the test on $x$. In both
branches of the target R recurrence replace
$s'_{f(i)}\eta z$ by $\eta(s_i z)$ to obtain exactly the source
recurrence, with the same factors $X-1$ and $X$.

The length equality preserves the rank difference. Since $\eta$ is
injective, the strict P degree bound carries back for every comparable
unequal pair. The interval map $z\mapsto\eta z$ is a bijection with
inverse induced by $\eta^{-1}$, by the order equivalences at both
endpoints. Reindexing the finite sum in the target reciprocity identity
by this bijection gives the source identity, including for $x=y$.
Thus the pulled back pair satisfies every normalization condition.
Uniqueness of the normalized families identifies both R and P on
every pair of indices. This argument assumes no positivity of coefficients
or equivalence between the two projective categories.
