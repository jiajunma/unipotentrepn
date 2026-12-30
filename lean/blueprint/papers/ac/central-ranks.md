# Reading both central signs in Proposition 9.5

This is the rank calculation in [D5](signed.md#d5-the-complete-formula)
for [#794](https://github.com/jiajunma/unipotentrepn/issues/794) and
[#689](https://github.com/jiajunma/unipotentrepn/issues/689). In the
[Lean definition of ranked](../../../CombUnipotent/Analysis/IntegralCycleFamilyRanks.lean)
the witnesses are a good filtration of the compact-finite vectors and
its ideal-layer ranks on the prescribed orbit table. Neither the
central character nor an input about wavefront cycles occurs.

## CR1. Passing from the algebraic module to ranks

Let $N$ have a good Harish-Chandra filtration $T$ and let $\pi$ be a
representation of the corresponding real classical group by continuous
linear maps on a complex topological vector space $Y$. Suppose
$p:N\to Y$ is complex linear, injective and intertwines each compact
operator with the action of the specified lift. Its image must contain
all compact-finite vectors. Suppose $\pi$ has a differential along the
native paths and $p$ intertwines its coordinate operators with the
operators of $N$ on the prescribed Lie directions.

The spaces $p(T_n)$ are a good filtration by the image calculation in
[S6](specialization.md#s6-passing-to-the-actual-continuous-representation).
Indeed the direction identity for $T$ supplies the required compatibility,
the compact action preserves the images, the finite pieces have finite
images and exhaustivity follows by lifting a compact-finite vector.
The graded map is onto and its kernel is zero by injectivity on the
original space. It transports every ideal layer and every point fibre.
Thus any reading of $\operatorname{gr}_T N$ gives a rank reading of
$\pi$. In particular use the common cycle of the saturated reductions
in [S5](specialization.md#s5-the-weak-reading-on-the-two-axes) for any
containing shape. This implication uses neither genuineness nor the
recognition of a genuine assignment.

## CR2. Products of ideal powers and fibres

Fix a commutative ring $B$, an ideal $I$ and a finite family of modules
$M_i$. Write $M=\prod_i M_i$. For any linear map $f:P\to Q$ one has
$f(IP)=I f(P)\subset IQ$, by applying $f$ to the finite sums of
multiples. Applying this inclusion to each projection gives
$IM\subset\prod_i IM_i$. Conversely, send $x_i\in IM_i$ into $M$
by the $i$th coordinate inclusion. Its image lies in $IM$ by the same
inclusion. The finite sum of these images is $(x_i)_i$. This proves
equality, also for an empty family. Applying the calculation to $I^k$
gives an isomorphism $I^k M\simeq\prod_i I^k M_i$, by restriction of
the coordinate projections with inverse the inclusion of the tuple.

For an ideal $\mathfrak m$ apply the same identity to $\mathfrak m$
acting on those power modules. The quotient of a finite product by the
product of the submodules is the product of the quotients. In fact the
map to the product is onto by choosing a representative at every
coordinate, and its kernel is the product of the kernels. Thus the
$\mathfrak m$-fibre of the power is the product of its individual
fibres. If $I\subset\mathfrak m$, the further quotient by
$I^{k+1}M$ does not change that fibre, since
$I^{k+1}M\subset\mathfrak m I^k M$. The same holds for each factor.

## CR3. Additivity of the weak reading

Take $B$ to be the ambient polynomial ring and $I$ the ideal of a
fixed orbit table. Assume each $M_i$ is Noetherian over $B$, with the
compatible complex scalar action. The finite product is Noetherian,
so its powers and all the individual powers are finitely generated.
At every table point $x$ its maximal ideal contains $I$. By CR2 the
complex dimension of the fibre of layer $k$ on the product equals the
sum of the dimensions on its factors. All these dimensions are finite,
since generators of the power span its fibre over the complex residue
field. Summing first over $k<n$ and then over the signed diagrams gives
the sum of the individual weak cycles at the **same** cutoff $n$.
The interchange is between finite sums and the coefficient maps to
integral cycles are additive.

If the individual readings have killing exponents $n_i$, take their
finite supremum $n$, with value zero for the empty family. For each
$i$, $I^nM_i=0$ by monotonicity. Hence $I^n M=0$ by CR2. On each
factor the terms added beyond $n_i$ vanish, so CR3 identifies the
sum with the sum of the given readings. Finite generation of the
layers of $M$ and the common killing power give a reading of $M$.
This includes zero modules, an empty orbit table and a zero cutoff.
No Noetherian assumption on the ambient polynomial ring is used.

## CR4. Finite sums of continuous representations

Given finitely many representations of the same group with rank readings
on the same table, choose their witnessing good filtrations $F_i$.
The coordinatewise filtration of the product is good. Indeed the group
laws, the differentiated action and compact stability hold coordinatewise.
A weak derivative on the product is obtained by expressing a continuous
linear form as a finite sum of its restrictions to the inclusions. Each
piece is finite dimensional. Every compact-finite vector has compact-finite
projections, so a common degree exists by taking a finite maximum.
The natural projections identify the associated graded module with
$\prod_i\operatorname{gr} F_i$ by the finite direct sum calculation in
[GradedSum](../../../CombUnipotent/Analysis/IntegralGradedSum.lean).
This proves finite generation. Each graded module is Noetherian by
[finite coordinate expansion](../../../CombUnipotent/Analysis/IntegralPolarNoetherian.lean)
for the given differential. Apply CR3 and transport across the graded
isomorphism. For a pair indexed by the two signs this gives the sum of
the two readings, one copy of each.

This rank calculation is independent of the residual geometry.
One still has to identify the sections, establish the signed sheet
multiplicities of [#338](https://github.com/jiajunma/unipotentrepn/issues/338)
and use genuine recognition at the application in Proposition 10.5.
