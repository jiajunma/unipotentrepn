# The group algebra operator of a coherent family

[Counting §3.3 and (3.17)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Operator comparison #875](https://github.com/jiajunma/unipotentrepn/issues/875) ·
[Detecting powers](power-column.md) ·
[The Verma numerator](../../../CombUnipotent/Annihilator/Numerator.lean)

Work with the given roots, Cartan, Weyl group, coherent-family system
and Verma basis in the project's counting model. Keep the hypotheses
for that basis and the existing numerator throughout. This calculation
does not supply the highest-weight character or root data.

Let $(b_w)_{w\in W}$ be the Verma basis and $\alpha_w$ the coordinate
functionals. To $z$ assign
$$
       a(z)=\sum_{w\in W}\alpha_w(z)[w]\in\mathbf C W.       \tag{N15}
$$
The assignment is linear by linearity of the coordinates. Evaluation
on $b_v$ leaves just $[v]$ by the coordinate identity for a basis.
The action of (N15) on Cartan functions is therefore exactly the
project's $\operatorname{matrix}(z)$. Both constructions are linear
in $z$, and they agree on every $b_v$ by the formula for the action
of the unit singleton and the existing Verma matrix lemma.

The homogeneous space $V_d$ is stable under every Weyl element by
the existing power identity. Its inclusion $j_d$ satisfies
$j_d(S_d(w)h)=R(w)j_d(h)$ by the definition of the restricted
representation $S_d$ of the Cartan action $R$. In particular $j_d$ is an intertwiner.
Under the equivalence between intertwiners and group algebra module
maps, its value and its underlying vector spaces are unchanged.
The scalar multiplication law of that module map at the specific
scalar $a(z)$ and the vector $h$ gives
$j_d(S_d(a(z))h)=R(a(z))j_d(h)$. Apply the full matrix comparison
above at $z$ to the right side.
Evaluating it at $b_\nu$ of (N14) gives
$$
    j_d(S_d(a(z))b_\nu)=\operatorname{matrix}(z)(\nu^d).
                                                               \tag{N16}
$$
For the coherent family labelled by the simple indexed by $u$, the
right side is the existing numerator by definition. Its value at $x$
is therefore also the Verma multiplicity sum in (3.10). The identities
are pointwise, with powers taken after evaluation of the weight.
They hold without a regularity assumption on $\nu$, including $d=0$.

Consequently, whenever an operator on the supported quotient is
identified with $S_d(a(z))$, (N14) gives precisely the numerator tests,
and on a factored operator $iTq$ they detect $T$ under the split and
injectivity hypotheses. The actual comparison of the basal elements
and strict spaces, and the first-degree and geometric assertions of
[#721](https://github.com/jiajunma/unipotentrepn/issues/721), are still
required.

The [first nonzero operator](projected-degree.md) detects FirstDegree. The normalized central idempotent also gives the column of every supported element.
