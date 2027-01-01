# Translating the Verma coefficient test

[Counting v4 (3.17)–(3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Comparison #877](https://github.com/jiajunma/unipotentrepn/issues/877) ·
[The Verma action](verma-action.md) · [First degree](projected-degree.md)

## The two actions on the actual coherent space

Keep the data of the Verma action. Write $W$ for the ambient Weyl
group, $H$ for the integral group at the chosen parameter, $\mathcal V$
for the coherent space and $\mathcal B$ for its standard basis.
Write $[w]$ for the element of the complex group algebra of $W$
supported at $w$ with coefficient one. For $z\in\mathcal V$ the map
$\alpha$ already used for the numerator is the linear extension of
$\mathcal B_w\mapsto[w]$. It is an isomorphism. Indeed the inverse
is the map from the group algebra constructed on its basis $[w]$
by sending $[w]$ to $\mathcal B_w$. The two composites are identity
maps by evaluation on the respective bases. No enumeration is required.

Take $u\in W$, $g\in H$. Denote the two actions from the standard
basis and tensor system by $L_u$ and $R_g$. The standard basis
equation gives $L_u\mathcal B_w=\mathcal B_{uw}$. For the right
action the centre condition and tensor invariance give the invariant
system, and integrality of $g$ gives
$R_g\mathcal B_w=\mathcal B_{wg^{-1}}$. Thus
$$
 \alpha(L_u z)=[u]\alpha(z),\qquad
 \alpha(R_g z)=\alpha(z)[g^{-1}].                         \tag{N18}
$$
Both sides of each identity are linear in $z$ and agree on every
basis vector by multiplication of singletons. Composing the identities
gives the simultaneous action. The two actions commute by associativity
and injectivity of $\alpha$.

## The arguments of the power test

Fix a natural number $d$, including zero. Use the action $\rho_d$
on homogeneous Cartan functions and put
$$
  F(z;\nu,x)=(\rho_d(\alpha(z))\,b_\nu)(x),\qquad
                  b_\nu(x)=\nu(x)^d .
$$
By the homogeneous action comparison, $F$ is evaluation of the
original matrix at $b_\nu,x$. The left matrix rule in
[Numerator](../../../CombUnipotent/Annihilator/Numerator.lean)
postcomposes the result by the action on Cartan functions. The
defining value of this action on a function $p$ at $x$ is
$p(\operatorname{transpose}(u)x)$. The right rule precomposes
the input by the action of $g^{-1}$. The equation for powers
sends $b_\nu$ to $b_{g^{-1}\nu}$. These substitutions give
$$
       F(L_uR_g z;\nu,x)
          =F(z;g^{-1}\nu,\operatorname{transpose}(u)x).   \tag{N19}
$$
The transpose in the point variable is taken at $u$. The explicit
inverse occurs on the weight variable. On the chosen simple family
the value on the right is the numerator itself, by the earlier
comparison on pure powers. These identities require neither a first
nonzero degree nor any extra assertion of simplicity after evaluation
at a different regular point.

For comparison on supported elements in degree $d$, take a list
in the group algebra acting by the prescribed rank-one formula
on the whole homogeneous space. Assume that $\alpha(z)$ and
$\alpha(z')$ belong to the sum of their left spans. The
[incomplete row criterion](incomplete-rows.md) applies to the
two elements themselves. Therefore $F(z)=F(z')$ as functions of
both variables exactly when $e\alpha(z)=e\alpha(z')$ for the
normalized central idempotent. A translate can be tested this way
when its Verma element belongs to the specified domain. This last
membership is automatic on the left. It still needs a stability
argument for the second action on a chosen sum of left spans.
