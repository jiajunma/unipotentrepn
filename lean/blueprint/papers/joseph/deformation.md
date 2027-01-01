# Computing the actual projective columns over the polynomial ring

[Counting v4 §§3.5–3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) · [#720](https://github.com/jiajunma/unipotentrepn/issues/720) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721) · [Tensor tests](tests.md)

We use the projective comparison of Soergel and the
[deformation method of Fiebig](https://arxiv.org/abs/math/0305378).
We give a proof for the finite systems here. In particular the
integral group need not be the Weyl group of an ambient Levi.
The calculation will identify the columns of actual Verma
multiplicities before making any comparison of cells.

## K1. Two columns and a wall

Fix the dominant regular parameter $\lambda$ of [W1](weights.md),
its integral Weyl group $H$ and longest element $b\in H$.
Within the given central character take just the weights in
$\lambda-\rho$ plus the root lattice. The shifted labels are
exactly $x\lambda$ for $x\in H$. Put
$$
       d(x,y)=[M(x\lambda):L(y\lambda)] .
$$
Use projectives $P_y$ with heads $L(y\lambda)$ from T4,
allowing root-lattice shifts of the initial dominant Verma.
Indeed all columns occur by separation in that root coset.
They have Verma multiplicities $d(x,y)$. For a tensor word
this is the calculation of maps to dual Vermas in T4, since
the dual Verma has the same composition multiplicities and
a projective with this head tests that one multiplicity.
For summands one can also obtain actual Verma flags as
follows. Order the finite set of parameters with higher ones
first in root order. The highest weight spaces for a maximal
parameter in a filtered object generate just a sum of copies
of that Verma. To see this, pass successively through the
flag. A newly added quotient at the maximal parameter lifts
by highest vectors, since no higher weight is present, and
their Verma maps split its projection. Other quotients do
not change the indicated weight space. Taking the quotient
by all the copies leaves a flag on the other labels.
This construction is functorial. A summand inherits the
ordered flag, with multiplicity spaces the images of
idempotents on the top spaces.

The dominant column has just $d(1,1)=1$ nonzero. The
opposite column has $d(x,b)=1$ for every $x$. Indeed
for **each** simple $s$ take a parameter $\nu$ with that
single wall as in T5, enlarging the translation lattice to
the full weight group for this calculation. The coefficients
are unchanged by W4. The simple integral root
$\alpha_s$ is sent to a negative root by $b$. Thus
the **root-sign** survival test of T5 applies directly
at this wall. It needs neither the later harmonic
criterion nor the comparison between different ambient
cosets in C-3.6. In particular T5 gives
$d(x,b)=d(xs,b)$, and $d(b,b)=1$. At the wall the labels
in the translated root coset are $x\nu$ for $x\langle s\rangle$.
The column with head $L(b\nu)$ again consists of ones,
by the same wall formula. Denote these two projectives
with all entries one by $P_b,P_b^s$.

Write $D_s$ for translation onto the wall, $U_s$ for the
reverse translation with the dual finite tensor. They are
adjoint in both orders, since the projections are the exact
primary projections. On Verma flags these maps respectively
identify each pair of labels and replace a label by its
two lifts, each once. For the reverse assertion a candidate
weight of the dual tensor from $x\nu$ to $y\lambda$ gives
a weight of the original tensor from $y\lambda$ to $x\nu$,
so the isolation proof applies with exactly the same
multiplicity. Hence by projectivity and the independence
of the Verma columns,
$$
                U_sP_b^s\simeq P_b,\qquad
                D_sP_b\simeq P_b^s\oplus P_b^s.              \tag{K}
$$
The projectives are determined by their characters since
the matrix of Verma multiplicities for the indecomposable
ones is unitriangular. This proof uses no point on all the
integral walls simultaneously.

## K2. Moving the common weight

Write $R=\mathbf C[\mathfrak h^*]$, $A=\widehat R_0$,
$\mathfrak m$ its maximal ideal, $K$ its fraction field
and $\xi$ the variable point. Use weights
$\mu-\rho+\xi$ for the old label $\mu$. The Verma
$\Delta_\mu$ over $A$ is free in the same PBW basis.
Form the finite tensor words used above, taking projections
by their **constant** central characters. These are genuine
projections over $A$. On a Verma flag use a central element
separating the finitely many distinct characters at zero.
A product of the linear annihilators for its values on
the flags kills the word, with one factor for each layer.
Blocks of factors with different constants are relatively
prime by unit differences, giving the projectors by the
Chinese remainder identity. Each original layer survives
or disappears as prescribed, and the projections are
canonical by the same argument on a common larger list.
PBW and the finite weight flag prove the tensor identity
over $A$ just as over the field. Thus these objects have
finite free weight spaces and Verma flags. Throughout we
can keep a fixed coset of the root lattice by the weight
decomposition.

We record the base change assertion for maps. For a word
$P$ starting at a dominant deformed Verma and a word $Q$
or a deformed Verma in the output block,
$\operatorname{Hom}(P,Q)$ is finite free over $A$. Its
formation commutes with reduction, localization and
passage to the residue fields used below, including
the subsequent completion at a linear prime. To see
this, move the tensor factors to the other side as duals
in reverse order. Each source projection becomes the
constraint that the corresponding part on the other
side be retained. Indeed distinct constant characters
have unit separation even after the specified base
changes. On returning to the initial dominant block
the desired Hom is just the weight space of the
initial highest weight. All its vectors are highest
by the top bound of D7 on the constant Verma labels
in that root coset. Taking that weight space commutes
with the indicated operations and gives a finite free
module. The same argument works for several starting
parameters using comparisons in their common output,
and at a single wall.

The endomorphism algebras are consequently complete.
An idempotent modulo $\mathfrak m$ lifts. Replace a
lift $e$ by $3e^2-2e^3$ repeatedly, squaring the order
of the error, and take the limit. Lift orthogonal
systems by taking complements successively. Hom between
summands is the corresponding image of a projector on
Hom between words. It retains base change and freeness,
as a finite projective over a local ring is free by
lifting a residue basis and splitting off the kernel.
Isomorphisms lift by lifting both maps and inverting
the composites by geometric series. A nonzero summand
has nonzero reduction by the same completeness. Thus
$P_y$ and the wall projectives have unique lifts up to
isomorphism, (K) persists, and ordered flags persist
by the weight-space argument of K1. We keep the same
names for the lifts. After passage to $K$ all Verma
labels with distinct constants as weights have different
central characters. Otherwise some ambient Weyl element
would identify the two moving parameters, forcing it
to fix the full variable and hence be the identity.
Each generic object here therefore splits into the
indicated Vermas, with multiplicities its flag ranks.
Extensions at a repeated highest label split by lifting
the highest lines.

## K3. Graph coordinates and possible denominators

The ordinary Harish-Chandra centre supplies the following
operators on the lifted regular block. For $f\in R$ the
action on the generic label $x$ is
$$
                      f(x^{-1}\xi)=(xf)(\xi).
$$
At the wall this is available for $f\in R^s$. Here is
the construction without any field-extension assumption.
At $\lambda$ an arbitrary polynomial in the displacement
variable can be prescribed to any finite order by a
Weyl-invariant polynomial in the parameter. Prescribe
its translates at the finite orbit, use the Chinese
remainder theorem for the powers of the distinct point
ideals, and average. At $\nu$ the same proof works
exactly for prescriptions invariant by $s$. Apply
the shifted centre theorem. The actions for increasing
precision converge in each finite free endomorphism
ring. Indeed over $K$ their matrices are scalar in each
generic summand, and the scalar differences have arbitrarily
high order at zero. In any $A$-basis of the Hom, changing
coordinates from those generic matrices costs only
finitely many fixed denominators. The least total order
of a product of nonzero series is additive by multiplication
of first forms. Thus the differences in $A$ have orders
tending to infinity. The limit gives the claimed natural
operator, with all algebra identities checked generically.

Put
$$
 E=\operatorname{End}(P_b),\quad E_s=\operatorname{End}(P_b^s),
 \qquad V(P)=\operatorname{Hom}(P_b,P).
$$
Use $V_s$ at the wall. Over $K$ the first two rings are
the tuple algebras indexed by $H$ and $H/\langle s\rangle$
because of the rank-one columns in K1. Their integral
forms embed into the corresponding tuples over $A$ by
the functorial ordered flag in K1. For $V(P)$ the right
action by precomposition includes the polynomial action
of the displayed formula. Its generic graph multiplicity
at $x$ is the multiplicity of $\Delta_{x\lambda}$ in $P$.
The other scalar ring is $A$ acting on the left.

Let $\delta$ be the product of equations of the integral
mirrors, one per positive root. After inversion of $\delta$
the regular graph projectors are available. For two
different labels $x,y$ the linear differences
$xf-yf$ span the moving equations of $yx^{-1}$.
They include a root equation up to the choice of the
linear $f$. Indeed the orthogonal complement of the
fixed space is spanned by roots orthogonal to that space
by the point stabilizer argument I2. One such root
suffices. For fixed $x$, multiply the separating factors
$$
            \frac{f_{\rm right}-(yf)_{\rm left}}
                         {(xf-yf)_{\rm left}}
$$
over the other $y$, choosing $f$ separately. The result
is the graph projector. On splitting off these pieces
the flag of each object becomes a sum of copies of just
one Verma on each piece, by the splitting by highest lines.
At a wall one may also isolate each pair of lifts by
summing its two interpolation polynomials and averaging
in the right variable by $s$. This keeps the same
values on the regular list and belongs to the extension
of $R^s$, hence isolates the wall label. In particular over $A[1/\delta]$
the map
$$
    \operatorname{Hom}(P,Q)\longrightarrow
             \operatorname{Hom}_{A,R}(V(P),V(Q))             \tag{H}
$$
for regular projectives is bijective, since testing
against one copy in each block is fully faithful on sums
of these Vermas. Thus any denominators in extending a
bimodule map back to the left can be taken to be powers
of these linear forms.

## K4. A single mirror

For an integral positive root $\beta$ localize $A$ at
the linear prime $(l)$ for $l=\xi(\beta^\vee)$ and
complete, obtaining a discrete valuation ring $D$.
Indeed in coordinates starting with $l$ each nonzero
series has a least power of $l$ with nonzero coefficient
in the remaining variables, which becomes a unit there.
Use $k$ for the residue field. It has characteristic zero.
On the regular block the reduced central characters
are now grouped in pairs $x,s_\beta x$. If two agree,
the identifying Weyl element fixes the generic point
of this hyperplane, hence fixes the hyperplane pointwise.
It is either the identity or $s_\beta$, and comparison
of constants gives the asserted pairs. This comparison
uses only finite-orbit separation over fields of
characteristic zero. One can pass to an algebraic closure
for interpolation, since the invariant polynomial
identities persist by averaging. Different pairs split
over $D$ by the separating centre and Chinese remainder
argument. Within a pair call the larger weight $+$,
the smaller $-$. They differ by a strictly positive
integer multiple of $\beta$. These are also the only
possible weights of highest vectors in this residue
block, by the same central and root-lattice tests.

The reductions of the regular projectives are projective
on these blocks. In fact the initial dominant Verma is
still projective over $k$ in its block. The only possible
different highest label linked to its parameter by a
root-lattice difference is the reflection in $\beta$,
which is lower or coincides by dominance of the constant
label. Thus the highest weight space again tests maps
exactly. Tensoring and taking primary summands preserves
projectivity. This reasoning works at every initial
shift used in K1. The residue objects have finite length
by the weight proof of W2–W4 with the finite candidate
labels above. The top-space and restricted-dual proofs
of K1 are valid over $k$ as well.

The upper Verma is projective. The lower one is simple,
and embeds properly in the upper by the positive integer
root embedding. The PBW minors in that proof vanish
identically on the specified hyperplane, so the proof
works over $k$. Thus the multiplicity $r$ of the lower
simple in the upper Verma is at least one. The local
part of $P_b$ reduces to a projective with one layer
of each kind. A projective with upper head has just
the upper Verma as its indecomposable cover. A projective
cover of the lower head, if present, must have one
lower and $r$ upper layers by the dual Verma calculation.
These claims follow by decomposing the finite length
projective into indecomposables and applying Hom into
the two dual Vermas as in K1. Consequently such a lower
cover is present, $r=1$, and the reduced part of $P_b$
is precisely that one indecomposable. Every reduced
projective under consideration is a sum of it and the
upper Verma. K2 over the completed local ring lifts
this decomposition. The upper Verma itself lifts as
the corresponding $\Delta_+$, since a lift with just
that layer is this Verma. Hom with source this upper
Verma on the pair is computed by the highest weight
space and has the same base change property.

Write $Q_0$ for the lifted part of $P_b$ in this pair.
Then
$$
    \operatorname{End}(Q_0)
     =\{(a,c)\in D^2:a\equiv c\bmod l\}=D_0 .
$$
The operators of K3 give the scalars and a difference
equal to a nonzero constant times $l$. A pair with
unit difference would give a nontrivial idempotent by
subtraction and division, contradicting the indecomposable
reduction. Thus $V$ on the two lifts gives $D_0$ and
a free rank one $D$ on the upper coordinate respectively.
The latter rank follows by the generic flag and K2.
Bimodule maps here are precisely $D_0$-module maps
by the same separating operator. For source $D_0$,
(H) is evaluation at one. For two upper modules it
is the scalar identity. From upper to $D_0$ the
module of maps has image ideal $(l,0)$. The lifted
inclusion $\Delta_+\to Q_0$ attains a generator when
composed with a generator $Q_0\to\Delta_+$. Indeed
in the residue field the former is the inclusion in
the flag and the latter is a nonzero map by base
change. Their composite in that order as an endomorphism
of $Q_0$ is nonzero. Hence the resulting element of
$(l,0)$ does not lie in $lD_0$ and generates $(l,0)$.
This proves (H) over every such completion.

## K5. Returning from the local tests

Map (H) is injective by its generic version and freeness.
For surjectivity express the unique generic lift in a
basis of the free Hom on the left. Its entries lie in
$A[1/\delta]$ by K3 and in every indicated completed
valuation ring by K4. Thus they lie in $A$. Indeed
each root power in a common denominator divides the
numerator by the least-power test in K4. The linear
forms are pairwise nonassociate primes, since their
quotients are power series domains, so their product
with the required exponents divides the numerator.
Membership in the right side of (H) can be tested after
each of these extensions since it consists of maps
commuting with the finitely many linear generators of
$R$. This proves full faithfulness for the lifted regular
projectives including all their summands. The identical
argument for the scalar tuples gives
$$
 E=\{(a_x)\in A^H:a_x\equiv a_{s_\beta x}
                            \pmod{\xi(\beta^\vee)}
                     \text{ for all integral }\beta>0\},      \tag{D}
$$
where $A^H$ in this tuple formula denotes the **product
indexed by** $H$. In particular right permutation by
$s$ acts on $E$. All formulae include an empty set of
mirrors, in which case splitting was already over $A$.

## K6. Translation as extension of scalars

Retain the chosen isomorphism $U_sP_b^s\simeq P_b$ in
(K). It embeds $E_s$ into $E$ by repeating each generic
wall coordinate on its two lifts, as is seen on the
Verma flags or after splitting over $K$. This gives
the right polynomial inclusion $R^s\to R$ on actions.
Adjunction and (K) give
$$
 \begin{aligned}
  V_s(D_sP)&\simeq V(P)|_{E_s},\\
  V(U_sQ)&\simeq
     \operatorname{Hom}(D_sP_b,Q)
                    \simeq V_s(Q)\otimes_{E_s} E .
 \end{aligned}
$$
In the second line use
$\operatorname{Hom}(D_sP_b,P_b^s)\simeq E$ by the
same adjunction. Postcomposition by $E_s$ and
precomposition via $D_s$ by $E$ give precisely the
two multiplications, by naturality. Composition gives
the second isomorphism because $D_sP_b$ is a sum of
two copies of $P_b^s$. In particular $E$ is free of
rank two over $E_s$.

The image of $E_s$ is the whole fixed subalgebra for
right permutation by $s$. It lies inside by the generic
description. Averaging that permutation makes the fixed
part a direct summand over $E_s$. The latter is a local
ring. Indeed it is finite commutative over $A$, and
modulo $\mathfrak m$ the endomorphism ring of an
indecomposable projective is local. To see this, maps
to its simple head give a scalar for each endomorphism,
and nonzero scalar implies invertibility by the finite
length kernel-image decomposition. Units lift by
completeness. Hence the fixed part is free over $E_s$,
necessarily of rank one by comparing tuple dimensions
over $K$. Its identity generates by reduction modulo
the maximal ideal and the finite generator determinant
argument. This proves equality.

Write $l_s$ for an equation of the simple mirror with
$s l_s=-l_s$. Then
$$
                  E=E_s\oplus E_s(l_s)_{\rm right}.
$$
Indeed an anti-invariant tuple has entries divisible
by $x l_s$ by (D) for the pair $x,xs$. On dividing by
that tuple of linear forms we get equal entries on
such pairs. For a different mirror pair the denominator
entries are congruent and nonzero modulo that mirror.
Cancellation in its domain quotient gives (D) for the
divided tuple. It is therefore in $E_s$. Uniqueness
follows from nonzero linear forms and the two opposite
eigenspaces. Since $R=R^s\oplus l_sR^s$ by even and
odd powers, multiplication identifies $E_s\otimes_{R^s}R$
with $E$. We obtain the explicit rule
$$
                  V(U_sD_sP)=V(P)\otimes_{R^s}R              \tag{W}
$$
up to the natural isomorphism just constructed. All
comparisons use the common moving weight $\xi$ on the
left. The variable acted on by the reflection in (W)
is the right one.

## K7. Reading a column in a reduced word

Give each linear polynomial degree two. Let $B_s$ be
$R\otimes_{R^s}R(1)$ where $(1)$ lowers degrees by one.
For a word $\underline y=s_1\cdots s_k$ let
$B_{\underline y}=B_{s_1}\otimes_R\cdots\otimes_R B_{s_k}$.
The empty word gives $R$. Forget grading and extend
on the left to $A$. Since $V(P_1)=A$ on the identity
graph by K1–K3, (W) identifies the resulting bimodule
with $V$ of the word of successive wall operations on
the dominant Verma in this order. Its generic multiplicities
count subexpressions, with each step retaining or
appending its simple letter on the right, by K1.

Take a reduced word for $y$. The label $y$ occurs just
once, and all other labels $z$ have $z\lambda$ strictly
higher than $y\lambda$ in the positive root order. Here
is an elementary order check. Use edges $a\to s_\gamma a$
for $\gamma>0$ integral with $a^{-1}\gamma>0$. Each edge
strictly lowers the weight by a positive integer multiple
of a positive root. On this order the map sending $a$
to the longer of $a,sa$ is monotone for simple $s$.
For one edge $a\to c$ this is immediate when the longer
choice is $a$ or when the edge is $s$. Otherwise
$sa\to sc$ is also an edge since $s\gamma>0$.
From $sc$ one reaches the longer choice for $c$.
Here the simple length test is the separating-mirror
test in W1. Induct on a reduced word by removing its
first letter. Both subexpression choices at that letter
reach the longer choice, which reaches the full word
by monotonicity. A proper subexpression has fewer
letters and so cannot give $y$.

Any indecomposable projective summand with head $t$
has a $t$ layer. A summand contributing a $y$ layer
requires $d(y,t)>0$, hence $t\lambda$ weakly below
$y\lambda$. Only $t=y$ is possible. Thus $P_y$ occurs
once, and all remaining summands have no $y$ graph.
The lift $P_y$ is indecomposable, since an idempotent
and its complement cannot both stay nonzero on reduction.
By full faithfulness its image is indecomposable too.
We have proved that the unique indecomposable summand
carrying the $y$ graph in the completed word has graph
ranks
$$
                         \big(d(x,y)\big)_{x\in H}.           \tag{C}
$$

For clarity about uniqueness and graded comparison, a
finite graded summand free over the left polynomial
ring with only scalar degree-zero endomorphisms and no
negative degree endomorphisms stays indecomposable
here. In homogeneous left bases a completed bimodule
endomorphism splits into its series of homogeneous
polynomial matrices of degrees bounded below. The
right generator equations hold separately in each
degree because the action is homogeneous. Thus an
idempotent has constant degree part zero or one, and
in the first case its lowest positive degree cannot
equal that of its square. Apply the same argument
to the complement in the second case. This works
after complexification of a real summand having these
properties, since each degree uses finite linear
systems. The endomorphism ring in the completed
comparison is local by the scalar part and the same
degree expansion for a geometric inverse. On the
projective side each indecomposable also has local
endomorphism ring as in K6. Given two decompositions,
write the identity of an indecomposable as the sum of
composites through the other summands. Some composite
is a unit in its local ring, giving a split inclusion
and hence an isomorphism with one of them. Thus (C)
applies to any graded summand with these endomorphism
properties and the indicated graph. Fixed polynomial
directions are allowed throughout. They are simply
tensored onto both sides via their common action.
