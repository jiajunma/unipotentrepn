# Restriction on the actual Springer fibres

[Sommers, §5](https://arxiv.org/pdf/math/0104162) · [#843](https://github.com/jiajunma/unipotentrepn/issues/843) · [Primitive forms](split.md) · [Operators S6–S8](../joseph/operators.md) · [Orbit contributions S9–S11](../joseph/springer.md) · [One-box restriction](degrees.md)

Here we prove the restriction rule needed for ordinary Springer
labels. The use of lines and the symbol convention are related to
[Shoji, §§1 and 3](https://arxiv.org/abs/math/0611415).
We work in characteristic zero with the actual component action
and give the descent of the top cycles explicitly. During restriction
we allow **all** admissible partitions. A length is called good
when its primitive form in P1 is symmetric. Other lengths are
called bad and have even multiplicity. The integer $n$ is the
rank of the isometry group, half the dimension rounded down.

## G1. The local systems on top components

Use the top-cycle definition of the ordinary Springer
representation in the normalization sending a regular
nilpotent to the trivial representation. For a point
$x$ take the vector space on the components of dimension
$\dim X_x$ in the fibre of the Borel resolution. For
$\chi$ of $A_x$ take its multiplicity space for this
component action. The Weyl operators on top cycles are
the specialized graphs in the simultaneous resolution.
We first identify the simple graph operator and explain
why the relations and simplicity hold on every nonzero
multiplicity space here.

In fact the simple graph is the sum of the diagonal
and the correspondence changing the flag on the line
of S2 with $x\in\mathfrak u_P$. To see the specialization,
use a regular Cartan direction and scale it by a parameter
$t$. Above the first flag allow the full Borel element
with that fixed Cartan coordinate. When $t\ne0$ it is
regular semisimple, since root coordinates can be
eliminated in height order by the nonzero simple and
nonsimple root values. The two flags differing by the
simple reflection share the partial flag. On its
rank-one quotient write the action, up to scalars,
as a triangular matrix with diagonal difference $ct$,
$c\ne0$, and upper entry $u$. The other eigendirection
$[z:w]$ satisfies
$$
                          ct z+u w=0 .
$$
The first flag is the line $[1:0]$. All other nilradical
entries are free. This equation gives the graph closure,
since the open $w\ne0$ solves for $u$ and on $z\ne0$
one solves for $t$. At zero it gives $w=0$ and $u=0$
each once. These charts cover the changed flag, and the
rank-one description is invariant under changes of the
partial-flag chart.

The diagonal acts by the identity. For the other component,
intersection with its input divisor is the one-equation
refined restriction $i^!$ in S6. Indeed for an irreducible
input off the identical-zero case the multiplicities
are the local lengths of the cut. On a component in the
divisor the self-intersection is the first Chern class of
the normal line $\mathcal L_\alpha$, represented by the
difference of its structure sheaf and the inverse line.
For the latter assertion use a rational section of the
line. The two sheaves are identified away from its zeros
and poles. Comparing their lattices inside rational
sections in codimension one, the signed lengths are the
orders of that section. Locally one writes the section
as $a/b$ and takes the difference of the lengths of
the quotients by $a,b$. This also follows by using their
common subsheaf and the two exact quotient sequences.
The projective-line direct image and refinement give
$q^*q_!$ on these classes. On a top cycle the direct
image gives degree for a generically finite image,
since the sheaf over its generic point has exactly that
dimension and no higher cohomology. A dimension drop
contributes zero. Pullback is the whole line with
multiplicity one by the product charts. Thus the
operator is (T) of S6 on top cycles, where the first
line twist has no effect on top coefficients.
The same computation applies to homological components
or their duals. Dualizing does not change any type
below by the matrix-block argument that follows.

The flag and nilpotent varieties are unchanged on
passing from $\operatorname{Sp}$ or $\operatorname{SO}$
to the connected adjoint action. The stabilizer maps
onto its adjoint image and the action on the flags
factors through it. Therefore simultaneous invariants
on the two-fibre product in S9 can be taken for the
original $A_x$. This also works for a central torus.
The group $A_x$ is elementary abelian by P2 with the
following extension. A bad multiplicity contributes a
symplectic group, connected and of determinant one.
For connectedness, the choices of a nonzero vector and
a vector pairing to one form an irreducible space, an
affine bundle over the nonzero vectors. Completing
these to a symplectic basis is locally the same problem
on the orthogonal complement. Local bases there are
obtained by successive paired pivots, giving open charts.
Induction from the zero space gives irreducibility of
the basis space, hence of the group. The top exterior
power of its alternating form gives determinant one.
The contraction of P2 is unchanged. Only good lengths
give bits, with the single even-sum restriction in
special orthogonal type.

Write $V_x$ for the top-cycle space for a single Borel
variety. The product term of S9 splits as
$$
             (V_x\otimes V_x)^{A_x}
                    =\bigoplus_\chi V_{x,\chi}\otimes V_{x,\chi}
                                                               \tag{10}
$$
since all characters have order dividing two. The S6
operators are equivariant for the stabilizer, and on
(10) they act on the separate factors. By S8–S10
each square lies in a subquotient of the regular
bimodule. Taking a nonzero vector in its other factor
shows that the Weyl relations hold on $V_{x,\chi}$
whenever nonzero. Each square must be a sum of terms
$E\boxtimes E^\vee$ with multiplicity at most one.
If the space contained two distinct types their
crossed and diagonal products could not all have
this form. Two copies of one type would also exceed
the multiplicity. Thus each nonzero space is simple
and self-dual. The same regular bimodule shows that
different orbit and character pairs give distinct
types. Every type occurs, by the full filtration of
S10. The trivial character gives exactly S11, including
the regular and zero normalizations. Central scalars
fix all flags, so a character nontrivial on their
image gives zero.

## G2. One restriction tower for all three series

For the induction replace the group in orthogonal
type by the **full** orthogonal group and use all
complete isotropic flags
$$
               0\subset F_1\subset\cdots\subset F_n
$$
with $\dim F_j=j$ and $xF_j\subset F_{j-1}$. Denote
the space on their top components by $U_x$. For a
character $\xi$ of the full stabilizer component
group, write $U_{x,\xi}$ for its eigenspace. In
symplectic type nothing changes. For either full
group the independent signs are now precisely those
of the good positive lengths by P2 and G1.

Here are the flag identifications. An adapted
isotropic basis extends to a hyperbolic basis by
choosing dual vectors and subtracting half their
mutual pairings on the opposite side. In odd dimension
also choose the remaining unit vector. Thus all flags
are conjugate by full isometries. Their stabilizers
in the connected group are Borels, by the upper
triangular matrices in such a basis, and the lowering
condition is precisely membership in their nilradical.
Indeed the dual side is forced by skewness and the
middle one-dimensional quotient when present has
zero skew action. In odd orthogonal dimension $-1$
changes determinant while fixing the flags. There
is one flag variety and $U_{x,\xi}$ is the special
orthogonal multiplicity space for the restricted
character if $\xi(-1)=1$, zero otherwise.

In positive even orthogonal dimension every full
flag stabilizer has determinant one by the paired
diagonal entries. There are two copies of the
Borel variety. They are exchanged by the involution
$\iota$ replacing only the last maximal space by
the other possibility. Indeed the two extensions
of $F_{n-1}$ are the two isotropic lines in its
two-dimensional orthogonal quotient. The induced
nilpotent skew element there is zero, so both
are allowed. The switch is algebraic, since over
each partial flag the two-point family has distinct
roots and exchanging the roots is regular in the
quadratic algebra. Both choices give the same
Borel subgroup in the connected group. In dimension
two the two full flags give two copies of a point.

Use the full signed Weyl group $B_n$ throughout,
with coordinates ordered as in A2, so that the
first line of the flag removes coordinate $n$.
For even orthogonal type take the ordinary D
operators on each flag component with labels
transported between components by an isometry
of determinant $-1$. This is independent of the
isometry, since their ratios are in the connected
group and the incidence operators are equivariant
under it on the family of fibres. In reference
coordinates this transport interchanges the two
vectors of the last hyperbolic plane in the flag
order. On root labels relative to a common Borel
this changes the sign of coordinate 1, interchanging
the fork roots $e_2-e_1,e_2+e_1$ and fixing the
other simple roots. Consequently $\iota$, which
keeps the Borel, conjugates the two labeled
operators by this diagram automorphism. Define
the single sign generator of $B_n$ to act by
$-\iota$. Its square is one, and the conjugation
just verified gives the semidirect product action.
All operators commute with the full stabilizer of
$x$. For rank one only $-\iota$ is needed. The
minus sign fixes the color convention in the tower
and disappears upon restriction to D.

Suppose some good length is present in even
orthogonal type. Then the stabilizer contains
a determinant-negative element by P2. Projection
onto one flag component identifies $U_{x,\xi}$
as a D-module with the space of G1 for the
restriction of $\xi$. Indeed the second vector
is determined by the first by transport and
the specified sign, and the square of a transporter
and ratios of transporters have determinant one.
Thus every nonzero $U_{x,\xi}$ is simple for the
signed group as well. The two extensions of the
same character exchange colors: changing the
sign on the second component intertwines the D
action and anticommutes with $-\iota$.
If there is no good length and the space is
nonzero, the primitive determinants show that
the full isometry orbit has two special orthogonal
orbits. The two flag components at $x$, with
our labels, then give the two distinct D-modules
of G1 for these two orbits, interchanged by
$-\iota$. Their sum is simple over $B_n$, as
a stable D-sum must contain either both or neither.
At dimension zero take one empty flag, with the
trivial action. These arguments retain both D
halves whenever they arise.

## G3. Lines and the lower partition

Let $n>0$ and project to $\ell=F_1\subset\ker x$.
In P1 coordinates write the kernel as the sum of
the last vectors of the strings, with coefficients
in the primitive spaces. Take $d$ minimal with nonzero
coefficient and let $h_d$ count the lengths at least
$d$ with repetitions. On the $d$ coefficient distinguish
a nonisotropic vector for the primitive form, called
case I, and an isotropic vector, called case II.
The first is possible only for a good length $d>1$.
Indeed $\ell$ itself must be isotropic and the form
on the kernel comes entirely from length one.
Case II for a good length requires multiplicity
at least two, and for a bad length all lines are
of case II.

Each indicated stratum is one orbit for the full
isometry centralizer. First the isometry group of
the primitive form acts transitively on the indicated
projective lines by orthogonal or hyperbolic
completion, with rescaling on a nonisotropic line.
Next, for $k>d$ use an intertwiner $L$ sending a
length $d$ initial vector to level $k-d$ of length
$k$, with any matrix on multiplicities. Its adjoint
commutes with $x$ since $x$ is skew, and kills the
length $k$ last level since $k>d$. The positive
degree operator $L-L^\dagger$ has finite exponential
and the exponential is an isometry commuting with $x$.
On the kernel it adds precisely the prescribed map
of last vectors from length $d$ to $k$. Thus every
higher coefficient can be removed successively.
The stratum is an open part of a projective space
in case I, of dimension $h_d-1$. In II at a good
length it has dimension $h_d-2$, since it uses the
smooth projective quadric of $d$-coefficients, with
the remaining higher coefficients free after scaling.
At multiplicity two this quadric consists of two
points. For II at a bad length the dimension is
$h_d-1$.

Let $y$ be induced on $\ell^\perp/\ell$. The rest
of the flag is a full flag for $y$, by pulling back
subspaces. Conversely a lowering flag for $y$ gives
a lowering flag for $x$ since the first line has
been included. This works for the two choices in
even orthogonal type. Compute $y$ at the representative
with only the $d$ coefficient.

* In I the selected nondegenerate string loses both
  the first and last levels, so replace $d$ by $d-2$,
  deleting zero.
* In II choose a hyperbolic pair in the multiplicity
  space beginning with that vector. Its string loses
  the last level and the partner loses the first
  level. Thus replace two $d$ by two $d-1$, deleting
  zeros. The two new strings pair perfectly and their
  multiplicity plane is hyperbolic, of the new symmetry.
  All other strings remain.

Write $f_x$ for the flag dimension. Formula (D) and
O4 give
$$
             4 f_x=\sum_j h_j^2-\epsilon\,o(\lambda)-2n,
                                                               \tag{11}
$$
since the Lie rank is $n$. In I the two column heights
$h_d,h_{d-1}$ each decrease by one and the odd row
count is unchanged. Thus
$f_x-f_y=(h_d+h_{d-1})/2-1$. This equals the stratum
dimension exactly when there is no length $d-1$.
In II only $h_d$ decreases, by two. The new odd count
minus the old one is $-2\epsilon$ at a good length and
$2\epsilon$ at a bad one. Substitution gives $h_d-2$
and $h_d-1$ respectively, always equal to the stratum
dimension. By fibre dimension on a homogeneous stratum
these and only these equality cases can contribute
top components.

## G4. Descent over the line stratum

Write $\mathcal G$ for the full isometry centralizer
of $x$ and $J$ for the stabilizer of the chosen line
in it. Put $A=\pi_0\mathcal G$, $A'=\pi_0\mathcal G_y$,
where the latter denotes the full isometry centralizer
in the quotient space. We use both component maps
$$
                       J\longrightarrow A,\qquad
                       J\longrightarrow A'.
$$
For a contributing stratum the space on its top
components, with the remaining flag operators, is
$$
 \{ f:A\longrightarrow U_y:
           f(a\,\bar j)=j^{-1} f(a)\quad(j\in J)\}.            \tag{12}
$$
Here $\bar j$ is the first component image and the
action on the values uses the second. The first group
$A$ acts by left translation. In particular a character
$\xi$ contributes one copy of $U_{y,\xi'}$ for each
$\xi'$ agreeing with it on $J$.

We verify this descent including the action. Order
the line strata by closing the higher minimum lengths
first, and for one length putting the isotropic
condition first. This is a filtration by closed sets
because zero earlier coefficients are closed and
the isotropy equation also holds when the given
coefficient vanishes. In the inverse images of
these sets take the subspaces on components of
dimension $f_x$. The successive top quotients are
the component spaces on the open differences, as
in S10. Every generator for the smaller signed
group preserves the filtration. It changes only the
remaining flag and the common partial flag remembers
the line. On fixing the line the operator is exactly
the one on the quotient. In a hyperbolic basis
starting with a vector of $\ell$ the stabilizer
of the line projects onto the isometries of the
middle block $\ell^\perp/\ell$. For a simple root
on that block the two flag refinements, their
projective line, the root line of S2 and the component
of $x$ on that root all project to the corresponding
data on the block. The off-block nilradical is
contained in both partial nilradicals and gives
no root component there. Thus the two-term map
and the line projection of S6 agree. In even
orthogonal dimension the switch of the last
maximal space descends to the same switch with
the same minus sign. Using paired reference bases
with the first line removed preserves the order
of the two fork labels, with transport as in G2.
For $n=1$ the smaller group is trivial.

Pull the stratum back by the orbit map
$\mathcal G\to\mathcal G/J$. This is flat and
preserves reduced structures under pullback as
in S9. Indeed the proof there uses only surjectivity
of the differential, which holds here by O1 in
characteristic zero and translation, and applies
on each component over its open image. The line
stratum is smooth by G3. The pulled-back flag
space is the product of $\mathcal G$ and the flag
space of $y$, by acting by the inverse of the first
coordinate. By closed extension, open restriction
and flat pullback in S6, the operators are the
constant product operators just verified. The
top components upstairs are pairs of a component
of $\mathcal G$ and a top component at $y$. Two
have the same image closure precisely when related
by right translation by $j$ on the first and
action by $j^{-1}$ on the second. In fact the
inverse image of an image is exactly the union of
these translates. This is closed upstairs, and
the dense-open and flatness argument of S9 gives
the same conclusion for its closure. By G3 and
the dimension formula, the top dimensions match
on the equality strata and there are no other
top contributions. Pullback therefore records
one copy of every member of each orbit, giving
(12). On the $\xi$ space the function is determined
by its value at the identity and is $\xi(a)^{-1}$
times that value. The equation in (12) gives exactly
the stated agreement. The filtration splits as a
representation by averaging over the two finite
groups, so the restrictions add with these
multiplicities.

## G5. Transfer of the bits

For each good positive length $l$ use a bit $\xi_l$
for the character which on a reflection of $U_l$
acts by $(-1)^{\xi_l}$. Different full-group bits are
independent. A nonexistent length has no bit. In
the symplectic case use also a fixed bit zero at
length zero. Here are the rules in (12).

At the chosen line the contraction by $h(t)$ in P2
preserves $J$ since $h(t)$ fixes the line as a
subspace. Thus the two component maps can be
computed on the primitive-space factors preserving
its $d$-line. In I there is an independent sign on
the selected nonisotropic line and an orthogonal
group on its complement. The sign acts on the
shortened string in the quotient, or trivially
there when it disappears. In II the stabilizer of
the isotropic line in the multiplicity space reduces
to a scalar on the line, its inverse on the partner
and an isometry on the perpendicular quotient.
In a basis ordered as line, quotient, partner,
conjugate the upper triangular block matrix by
$\operatorname{diag}(t,1,t^{-1})$ to obtain this
diagonal part at zero. The scalar acts on the
shortened pair with determinant one. Only the
complementary primitive isometry can contribute
a determinant bit. All these diagonal actions
are realized by the indicated tensor isometries
of P1. This proves both necessity and sufficiency
of the following rules.

* At an unchanged good length keep its bit. If
  there are still rows of length $d$ with a bit,
  keep that bit too.
* In I assign the bit at $d$ to the new length
  $d-2$. If already present it must agree with
  the old bit there. For $d=2$ in C the deleted
  string therefore requires bit zero. Recall from
  G3 that I also requires absence of $d-1$.
* In II at a good length the shortened pair has
  bad length or disappears. If no $d$ remains,
  either original bit has the same restriction.
  This includes exactly two primitive dimensions,
  where the two lines of the quadric must both
  be kept.
* In II at a bad length the new length $d-1$
  is good. Keep its previous bit if present.
  Otherwise both choices contribute, except for
  zero in C where use the single fixed zero.

The rules are for full flags and full component
characters. Projection to the original group is
as in G2. In particular the even-sum constraint
on **elements** in the orthogonal group will be
imposed by identifying characters differing by
the common determinant.
