# First nonzero operators and central projection

[Counting v4 (3.17)–(3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[First degree and the central summand #876](https://github.com/jiajunma/unipotentrepn/issues/876) ·
[Supported restriction](supported-quotient.md) ·
[The Verma element](verma-action.md) · [Power tests](power-column.md)

## The first degree of the given simple family

For the coherent family of the simple indexed by $u$ let $a_u$ be
its Verma element. Write $A_d$ for the action of $a_u$ on the actual
degree $d$ space of Cartan functions spanned by pure powers.
For every weight $\nu$ the function underlying $A_d b_\nu$ is the
numerator at $u,d,\nu$ by (N16). Hence
$$
    A_d=0\quad\Longleftrightarrow\quad
    \text{the numerator at }u,d,\nu\text{ is zero for every }\nu .
$$
Forwards evaluate the zero operator at each power. Backwards the
power test vanishes at every input and at every Cartan element, so
injectivity on the entire operator space gives zero. Negating the
equivalence shows that a nonzero operator is exactly the existence of
one weight with nonzero numerator. Equivalently, some weight and
some Cartan element give a nonzero scalar, since a function vanishes
if it is zero at each point. Apply the zero test at each $e<d$ and
the nonzero test at $d$. This is the original
[FirstDegree](../../../CombUnipotent/Annihilator/Numerator.lean)
in the given model. At $d=0$ no lower-degree condition is required.
The criterion gives at most one degree, since the nonzero operator
at the smaller of two distinct proposed degrees contradicts vanishing
below the larger. It gives no existence or numerical value by itself.

## The central summand of the actual left span

Use the finite group, simple $S$ on $Z$, the inclusion $i$ into
$P$ on $V$, split row map $q$, left inverse $p$, section $f$ and
rows of the [supported quotient](supported-quotient.md). Denote
the restriction on the supported span $W$ by $D$. For an arbitrary
group algebra element $r$ use $\rho_S(r)$ and $\rho_P(r)$ for the
two actions. Write $\mathcal L$ for the normalized matrix lift and
$$
             e=\mathcal L(1_Z),\qquad b=qi.
$$
By the two-sided matrix lift identity at a unit multiplier,
$$
             er=\mathcal L(\rho_S(r))=re .
$$
Since $\rho_S(e)=1_Z$, $e^2=e$. For $w\in W$ intertwining gives
$i\rho_S(w)z=\rho_P(w)i(z)$ for every $z$ by linear extension from
group elements. Applying the full ambient factorization at $i(z)$
gives $iD(w)b(z)$ on the right. Cancel $i$ pointwise. Therefore
$$
             ew=\mathcal L(D(w)b)=L(D(w)).                 \tag{N17}
$$
No multiplicity-one hypothesis has been used. With nonzero row
vectors and reconstruction, $L$ lands in $W$ and $D L=1$. Thus
$ew$ lies in $W$, $D(ew)=D(w)$ and $eL(T)=L(T)$ for every $T$.
It follows that $ew=ew'$ precisely when $D(w)=D(w')$. In particular
$ew=0$ exactly when $D(w)=0$, or equivalently when $\rho_P(w)=0$.
For the zero case use $\mathcal L(0)=0$ by additivity or compare
with the zero input.

Let $W_0$ be any subspace of $W$ annihilating all of $V$.
Restriction descends to $\bar D$ on $W/W_0$. The central projection
also descends, with values in the group algebra itself, by the linear
map $L\bar D$. Indeed its value at $[w]$ is $ew$ by (N17).
Consequently two quotient classes have equal central values exactly
when their restrictions agree. For a homogeneous ambient space the
same equivalence holds for $\Phi_d(i\bar D(-)q)$, by the power-column
test. In particular on representatives
$$
      \Phi_d(iD(w)q)=\Phi_d(iD(w')q)
      \quad\Longleftrightarrow\quad ew=ew' .
$$
For the test of the actual action use $\rho_P(w)=iD(w)q$ on all
vectors. Zero targets, repeated or empty lists and degree zero
are included. These statements do not assert faithfulness on the
whole quotient, closure of an arbitrary list under the right action,
or the basal row formulas and specialness still needed in
[#721](https://github.com/jiajunma/unipotentrepn/issues/721).

The [two Verma actions](verma-translations.md) determine both substitutions. The [incomplete row calculation](incomplete-rows.md) gives the central fibres and residual kernel without a spanning condition.
