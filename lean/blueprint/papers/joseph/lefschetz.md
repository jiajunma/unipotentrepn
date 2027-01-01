# The graded summand of a reduced word

[Graph flags](hecke.md) · [The projective column](deformation.md) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721)

We use the absolute Lefschetz induction of
[Elias and Williamson](https://arxiv.org/abs/1212.0791).
For this calculation we keep a single map to shorter summands.
The verification below of the required injectivity uses
only the two graph coordinates of the last letter. We use
$\bar B=B\otimes_R\mathbf R$ for reduction on the right.
Fix a linear form $\rho$ strictly positive on all simple
coroots of the reflection system in H1. This letter in the
graded calculation is independent of the shift in K1.

## H5. Signs and a weak Lefschetz test

A real graded finite space has a symmetric nondegenerate
form pairing opposite degrees and a self-adjoint operator
$L$ of degree two. Use one parity of degrees, that of $n$.
The Lefschetz isomorphisms are $L^i:V^{-i}\to V^i$
for $i\ge0$. The sign rule with index $n$ requires these
isomorphisms and definiteness of
$$
        (u,L^i u')\quad\text{on}\quad
        \ker(L^{i+1}:V^{-i}\to V^{i+2})
               \quad\text{of sign }(-1)^{(n-i)/2}
$$
for $i\equiv n\bmod2$. The kernel is the primitive
space. An orthogonal direct summand stable under $L$
inherits the rule with the same index, since the maps
and kernels split. In a continuous one-parameter family
of perfect forms and Lefschetz operators the rule persists
on any interval on which the isomorphisms persist.
Indeed $V^{-i}$ is the orthogonal direct sum for this
test of the primitive space and $LV^{-i-2}$, since the
latter is nondegenerate by the next isomorphism and
its orthogonal is exactly the kernel. Thus take the
difference of the two signatures, each locally constant
by diagonalization and continuity. This decomposition
also splits $V$ into mutually orthogonal strings of
primitive vectors and their successive powers of $L$.
To see orthogonality for strings of different lengths,
move all powers to the shorter vector when degrees
are opposite. For equal lengths diagonalize the primitive
form. Completeness follows by the decomposition in
nonpositive degrees and the isomorphisms.

For later use the tensor product of two such spaces,
with the sum operator, has the rule with the sum
index. Reduce to strings of lengths $c,d$, with bases
$e_j=L^je_0/j!$, $0\le j\le c$, and similarly on the
second factor. On the first define the lowering
operator $Fe_j=(c-j+1)e_{j-1}$, zero at $j=0$.
Then $[L,F]$ is the grading and $F$ is adjoint to
$L$ in the positive metric with squared norms
$\binom cj$. The original form pairs $e_j,e_{c-j}$
by $\binom cj(e_0,L^ce_0)/c!$. Use sums of the two
operators on the tensor space. It decomposes into
strings by choosing a vector of lowest degree killed
by $F$, and passing to the positive-metric orthogonal
complement of its string. For weight $-i$ the identities
$FL^j u=j(i-j+1)L^{j-1}u$ and the norm recurrence
force $i\ge0$ and give exactly the powers through $i$.
Thus also the primitive spaces are the lowest vectors
of these strings. The operator
$w=\exp L\exp(-F)\exp L$ sends $e_j$ to
$(-1)^j e_{c-j}$, by multiplying the two by two
unipotent matrices on the degree $c$ binary forms with
$e_j=\binom cj X^j Y^{c-j}$ and $L=X\partial_Y$.
It acts diagonally on tensors and sends a lowest
vector $u$ of weight $-i$ to $L^i u/i!$. On all tensors
of that weight the form $(u,wu)$ is diagonal in the
product basis with sign
$(-1)^{(c+d-i)/2}$ times the two bottom signs. This
gives exactly the asserted rule.

Here is the weak test. Suppose $d:V\to U$ is a degree
one map intertwining the two operators and injective
in negative degrees. Suppose $U$ satisfies the sign
rule, and $(du,dv)_U=(u,cLv)_V$ with $c>0$.
If $L^i u=0$ in degree $-i<0$, then $du$ is primitive
and its test against itself is
$c(u,L^iu)=0$. Hence $du=0$, so $u=0$. Opposite
dimensions agree by the form. This proves the
isomorphisms for $V$. A zero auxiliary space and
degree zero cause no exception.

## H6. Data for the induction and the last letter

We shall construct for each $x$ a real summand $B_x$
of a reduced word, with both characters $C_x$. The
notations $B_s$ and $B_1=R$ have their previous meanings.
The form is the orthogonal summand form, with the
normalization on the top graph of H4. The bottom in
degree $-\ell(x)$ is one-dimensional and there is
nothing below it. On $\bar B_x$ require the sign rule
of H5 for $L_\rho$ with index $\ell(x)$. In particular
the top degree is $\ell(x)$ with dimension one. A sum
of unshifted such modules of one parity will be called
polarized with index $n$ if the copies of $B_z$ are
orthogonal with forms positive multiples of their
given forms times $(-1)^{(n-\ell(z))/2}$.
It then has the sign rule of index $n$ after reduction.
Conversely, on an unshifted sum a perfect invariant
form giving that sign rule on reduction has such an
orthogonal presentation. By (F) the maps of degree zero
between these modules are scalars on each type and zero
between different types. Thus diagonalize the ordinary
symmetric forms on the multiplicity spaces and check
each sign on its bottom primitive vector. Here (F)
applies to the constructed summands as in H3. It also
excludes negative degree maps between them, by the
triangular formula for $C_x$ and the dot product of H1.

In addition construct, for any linear $\lambda$ with
$\lambda(\gamma^\vee)>0$ on
$I_x=\{\gamma>0:x^{-1}\gamma<0\}$, a bimodule map of
degree one
$$
 D_x:B_x\longrightarrow F_x,\qquad
 D_x^*D_x=L_\lambda-R_{x^{-1}\lambda},                        \tag{A}
$$
where $F_x$ is polarized with index $\ell(x)-1$
and only uses $B_z$ for $z<x$. Require that on right
reduction the kernel be confined to degree $\ell(x)$.
For the unit the zero map to zero suffices. Throughout,
$*$ on maps denotes the adjoint of H4.

For the step put $E=B_x B_s$, writing juxtaposition
for tensor over $R$. Consider on $\bar E$
$$
                L(t)=L_\rho+t\,(B_x\rho B_s),\qquad t\ge0,
$$
where the second term multiplies in the gap. For
$t$ sufficiently large the sign rule holds with
index $\ell(x)+1$. Indeed lift a homogeneous right
basis of $\bar B_x$ to $B_x$. The two sets $u\otimes
(1\otimes1)$ and $u\otimes j(1)$ form a basis on
reduction, in degrees respectively one lower and
one higher. In these coordinates the matrix of $L(t)$
has diagonal $L_\rho,L_\rho$, top right zero and lower
left $P+t\,\rho(\alpha_s^\vee)\operatorname{id}$,
for a fixed degree-prescribed correction $P$. This
follows by moving a polynomial through the last
letter by (L). The lower subspace pairs to zero with
itself since $j^*j$ is multiplication by $\alpha_s$.
The cross pairing is the original reduced form since
$m(1\otimes1)=1$. Rescale the two bases by
$t^{-1/2}$ and $t^{1/2}$ respectively. The limiting
form and operator are the tensor with a two-place
string, cross pairing one and raising coefficient
$\rho(\alpha_s^\vee)>0$. The claim follows from H5
and openness of the isomorphisms.

For a descent $xs<x$, we use also the following
consequence of having constructed $B_x$ from a word
ending in $s$. It is a summand of $B_{xs}B_s$,
a sum of unshifted modules by the ascent construction
below. Thus $B_x=M\otimes_{R^s}R$ for a graded
$(R,R^s)$-bimodule $M$, absorbing the shift. To see
this, endomorphisms of the extension of $B_{xs}(1)$
from the right invariant ring are the extension of
the endomorphisms over that ring. This follows by
adjunction and the right basis $1,\alpha_s/2$. In
degree zero the component with $\alpha_s/2$ would
use a negative endomorphism, impossible by (F) on
the unshifted sum. Thus the idempotent comes from
downstairs. It follows that
$$
                    B_xB_s=B_x(1)\oplus B_x(-1)               \tag{D}
$$
by expanding the middle $R$ in that basis. The
last-letter multiplication $m$ is the identity from
the first summand to $B_x(1)$ in shifted notation.
After right reduction $L(t)$ is now exactly the
two-string matrix above with $P=0$. The diagonal
invariant part of the middle $\rho$ and the term
involving $\alpha_s^2$ vanish at zero. For $t>0$
H5 gives the isomorphisms by the tensor strings,
and the sign rule follows throughout $t>0$ by
continuity from the limit. In (D) the first summand
is isotropic for the invariant form even before
reduction, since its pairing with itself would
give a map $B_x(1)\to B_x(-1)$ of degree zero,
excluded by the negative-degree bound.

## H7. Lefschetz for an ascent

Assume the data of H6 through length $m=\ell(x)$,
including the ascents used to construct these modules
and their sign rules for all $t\ge0$, and the descent
statements there. Suppose $xs>x$. Use (A) for
$\lambda=\rho$ and form the degree one map on $E$
$$
 d=\left(D_x B_s,\sqrt{\gamma}\,(B_x m_s)\right)
          :E\to F_x B_s\oplus B_x,\qquad
 \gamma=(x^{-1}\rho)(\alpha_s^\vee)+t\rho(\alpha_s^\vee).
$$
Here $m_s$ is multiplication on the last letter.
The constant is strictly positive since $x\alpha_s>0$.
By H4 and (A),
$$
     d^*d=L_\rho+t(B_x\rho B_s)
                          -R_{s x^{-1}\rho+t s\rho}.          \tag{B}
$$
Indeed (L) with the linear form $x^{-1}\rho+t\rho$
replaces the right term from (A) by the two new
terms. The last right multiplication is zero on
reduction. The map intertwines $L(t)$ on reduction
with the analogous operator on the first target and
$L_\rho$ on the second, since the gap becomes a
right multiplication on applying $m_s$.

The reduced map is injective below $m+1$.
The kernel of $m_s$ on a single letter is the twisted
graph $R_s(-1)$, generated in degree one by
$(\alpha_s\otimes1-1\otimes\alpha_s)/2$.
The multiplication sequence splits on the right
and on the left separately. Thus after tensoring
and reducing on the right its kernel is precisely
$\bar B_x$ with degrees raised by one, since the
twist fixes the positive ideal. The first component
of $d$ on this kernel is just the reduced $D_x$
into the analogous kernel for $F_x$. This proves
the claimed injectivity.

For $t>0$ each summand of $F_x B_s$ has the sign
rule of index $m$ by the previously constructed
ascents and the descent result of H6. Its scalar
sign is exactly that required by the index of
$F_x$. The last $B_x$ has the same rule. The
weak test of H5 applied to (B) gives the Lefschetz
isomorphisms.

For $t=0$ separate the downward summands $B_z$
of $F_x$, those with $zs<z$. If $u$ in degree
$-i<0$ satisfies $L(0)^iu=0$, the component of
$du$ in $B_z(-1)$ of (D) is zero: it has underlying
degree $-i$ in $B_z$, and the left Lefschetz
isomorphism there is known. The components in
$B_z(1)$ are isotropic and stay there under the
left action. Thus in $(du,L(0)^{i-1}du)$ only the
upward summands and $B_x$ contribute. They have
the common sign rule of index $m$, and these
components are primitive. By (B) the sum is zero,
so all these components vanish. In particular
$(B_xm_s)u=0$. But
$$
          (F_x m_s)(D_x B_s)=(D_x)(B_x m_s)
$$
in the evident tensor notation. On the only remaining
summands $B_z(1)$ multiplication is an isomorphism
to its own copy by (D), so also those components
vanish. This gives $du=0$ and hence $u=0$. We have
proved the isomorphisms at zero as well. By H5 and
the large-$t$ calculation the sign rule holds for
every $t\ge0$.

## H8. Splitting off the lower positions

Still let $xs>x$. Both characters of $E$ equal
$C_x C_s$ by H3 and have only nonnegative powers by
H1. For $y<xs$ put $k=\ell(y)$. By (F) the dimension
of degree-zero maps $B_y\to E$ is the constant
coefficient at $H_y$ in $C_xC_s$, and there are no
negative degree maps. Such a degree-zero map is
determined by its value on a single bottom vector
of $\bar B_y$. To prove this, first restrict to the
top support $\Delta_y\subset B_y$ from H2. The
quotient has upper character $C_y-H_y$, so by (F)
has no degree-zero maps to $E$. Thus the restriction
is injective. The Hom from $\Delta_y$ has no negative
degrees, so degree-zero maps from it remain independent
on right reduction by H3. Its generator maps to a
nonzero vector of $\bar B_y^k$ under the inclusion,
again by the single-graph injection in H3. The space
$\bar B_y^k$ is one-dimensional and is generated by
$L_\rho^k u_y$ for a bottom vector $u_y$ by the
inductive sign rule. Therefore evaluation on $u_y$
is injective as asserted.

The resulting vectors in $\bar E^{-k}$ are primitive
for $L(0)$ since the maps commute with the outside
actions. For maps $f,g$ the endomorphism $g^*f$ of
$B_y$ is scalar and
$$
     (fu_y,L(0)^k gu_y)=(g^*f)(u_y,L_\rho^k u_y),
$$
with positive last scalar factor by induction. H7
makes the pairing on this Hom space definite of sign
$(-1)^{(m+1-k)/2}$. Its basis maps can therefore be
orthogonalized and rescaled. Composing each with its
adjoint then splits a copy of $B_y$ with exactly that
form sign. Different indices give orthogonal copies
by the absence of degree-zero maps between them.
By (H) all the constant lower coefficients have now
been removed. The orthogonal complement, denoted
$B_{xs}$, has character $C_{xs}$ for both flags,
is constructed in the sense of H3, and has scalar
degree-zero endomorphisms by (F), hence is indecomposable.
In particular all the coefficients used in this
splitting are nonnegative integers.

The whole bottom in degree $-m-1$ lies in the complement
by the two-element basis of H6 and the shorter lengths
of the removed modules. H5 gives the sign rule on
the complement, including the positive bottom sign.
For two constructions with the same top index $w$,
(F) gives a one-dimensional Hom in degree zero in
both directions. Every nonzero such map is generically
nonzero on the top graph, by the quotient argument
above with $C_w-H_w$. Their composites are nonzero
scalars, giving an isomorphism. In either construction
the top graph has the same normalization by H4, so
pulling back one form gives a **positive** scalar
times the other: it is a constant multiple by the
endomorphism calculation, and on the top graph that
multiple is a square in the real function field.
Evaluate away from its poles and zeroes. This proves
independence of the chosen last letter, and gives
(D) of H6 for any right descent once the ascents
to this length have been constructed. Reversal of
the tensor word gives the summand for $w^{-1}$,
with the same positive comparison. Indeed it has
the inverse indices in both flags, characters
$C_w^*=C_{w^{-1}}$, and H4 identifies its form on
the reduced top graph. Here the graph comparison is
over the fraction field, before setting variables
to zero.

## H9. Supplying the next map

For $w=xs>x$ and $\lambda$ positive on $I_w$ use
(A) at $x$, since $I_w=I_x\sqcup\{x\alpha_s\}$.
Use $d$ from H7 before reduction with $\rho$ replaced
by $\lambda$ and $t=0$. It still has positive
$\gamma$, satisfies (B) with the new linear form
and is injective on reduction below degree $\ell(w)$
by the same kernel proof. Restrict the source to
the orthogonal summand $B_w$. In a downward
$B_z B_s$ of the target the projection of this
map onto $B_z(-1)$ is zero as a bimodule map.
Indeed the original degree one gives degree zero
on the unshifted $B_z$, impossible for $z\ne w$.
The remaining $B_z(1)$ is isotropic. Omit all the
downward terms. This does not change the adjoint
square, even before reduction. It also preserves
the kernel bound on reduction by the commuting
multiplication square of H7. The remaining target
is polarized with index $\ell(w)-1$ by the ascent
splittings of H8 and the signs on $F_x$. All labels
are strictly below $w$: for $z<x$, both $z,zs$
are below $xs$ by H1 and length, and $x<xs$.
This gives (A) for $w$.

Starting from $R$ and its zero map first do H7 and
H8 for all ascents from the current length. Supply
H9 for the resulting modules, then the descent case
of H6 at this length, and repeat. This proves the
induction for the entire finite group. In particular
no degree statement about an as yet unconstructed
summand enters (F) or the splitting. Reversing (A)
using H4 provides also a degree-one map on $B_x$
with adjoint square
$$
                       R_\lambda-L_{x\lambda}                \tag{A'}
$$
for $\lambda$ positive on $I_{x^{-1}}$, with shorter
indices and the same polarization of the target.
One can use isometries after the positive rescalings
in H8. Both constructions may use prescribed nested
reduced words, adding one letter at a time at the
appropriate end.

Every word now splits into shifts of the $B_x$
by the ascents and descents. These are all the
indecomposable graded summands up to shift. In fact
endomorphisms of degree zero of a finite graded
sum preserve the increasing filtration by the
degrees of its shifted generators in the following
sense: a map $B_z(i)\to B_y(j)$ of degree zero
requires $j\ge i$, with equality only for equal
labels. Thus the strictly triangular part is
nilpotent, and the diagonal blocks at each shift
and label are ordinary matrices. An idempotent
is conjugate to its diagonal part $p$ after this
ordering. For an idempotent $e$ with that diagonal,
$ep+(1-e)(1-p)$ is congruent to one modulo the
strictly triangular ideal and intertwines them.
This proves the assertion by diagonalizing the
ordinary idempotents.

## H10. The multiplicities in a highest weight block

The rank of graph $x$ in $B_y$ is $h_{x,y}(1)$ by
the flag calculation, where $h_{y,y}=1$ and outside
the order the coefficient is zero. This summand
satisfies all endomorphism hypotheses of K7 by
(F). Its complexification therefore computes
$$
            d(x,y)=h_{x,y}(1),\qquad
            T_y=\left.C_y\right|_{v=1}.                     \tag{M}
$$
Here $T_y$ is the actual projective column acting
on the right as in T6. At a regular parameter the
row of the simple $c_y$ in the group basis is dual
to these columns under the ordinary dot product
by W5. This works separately on every integral
block and is unchanged by the positive representative
of an ambient coset by C-3.6. The real realization
used to prove H5–H9 applies to the complexified
reflection space by extension of scalars. If a
complement is fixed, the simple-letter tensor
products and all their decompositions extend by
tensoring with its polynomial ring, the same on
the left and right. In (F) this adds only positive
polynomial degrees besides the constants, so the
endomorphism hypotheses persist. Thus (M) applies
to any integral root subsystem in the question.

## H11. The sign and the order

The [signed pairing](inversion.md) proves the Laurent identity below by
regular induction. The [two regular bases](double-cells.md) then give
order reversal directly on the complex double cells. Their comparison
with the projective basis uses the preceding geometric steps.

The [component quotient](cell-quotient.md) computes the character on
the right factor. The [constituent calculation](constituents.md)
proves sign reversal for the relation witnessed by nonzero
intertwiner dimensions on reachable components. The [Coxeter comparison](transport.md)
and [signed label map](labels.md) identify these relations across
matched systems. The geometric comparison is still required.

Let $\epsilon$ be the linear automorphism of the Hecke
algebra with $\epsilon(H_s)=-H_s^{-1}$. It sends
$H_z$ to $(-1)^{\ell z}\overline{H_z}$, as follows
either from the inverse rule of H1 or by checking the
two length cases directly. It commutes with bar.
For all $x,z$,
$$
 [H_b](H_x H_z^{-1})=\tau(H_z^{-1}H_b H_x)
                    =\tau(H_{z^{-1}b} H_x)=\delta_{x,bz}.
$$
Here $b$ is longest, so $H_b=H_z H_{z^{-1}b}$.
The top coefficient of a bar-fixed element is fixed
by $v\leftrightarrow v^{-1}$ by triangularity.
Consequently
$$
 [H_b]\big(C_y\,\epsilon(C_t^*)\big)
   =\sum_z(-1)^{\ell z} h_{bz,y} h_{z,t}
   =(-1)^{\ell t}\delta_{y,bt}.
$$
Indeed the sum lies in $\mathbf Z[v]$ so is constant,
and its constant term uses both leading entries.
Setting $v=1$ and taking $t=bu$ proves
$$
          c_u=\sum_x(-1)^{\ell u+\ell x}h_{b x,b u}(1)x
                  =(-1)^{\ell u}\epsilon(b\,T_{bu}),          \tag{I}
$$
since its dot product with $T_y$ is $\delta_{uy}$.
Now $\epsilon$ acts on group elements by the sign.

Inside $\mathbf C H$ draw the basal edges for $c$
and for $T$ with the two multiplication actions.
In the dual bases a group matrix is inverse transpose
since the dot product is invariant. Thus the $T$
arrows reverse the $c$ arrows, with the same index
sets for the strongly connected components. The
corresponding quotient spaces have dual actions:
in the matrices retain the rows and columns of the
component. This gives the correct matrices since
every path leaving the component in its principal
span stays out, also when taking an inverse group
element. Hence the right types on the same index
set are dual, which is the same list by I5.
On the other hand (I) takes the $T$ basis to the
$c$ basis by left multiplication of the indices
by $b$ and individual nonzero scalars, while twisting
by sign and conjugating the left action by $b$.
Consequently $D\mapsto bD$ reverses the reachability
order on the $c$ double cells and takes the right
types exactly to their sign twists. This is an
involution since $b^2=1$. Passing to the ambient
group preserves the principal-span inclusions by
L9, so in the notation of C-3.20
$$
        S\le_{LR} T\quad\Longleftrightarrow\quad
        T\otimes\mathrm{sgn}\le_{LR}S\otimes\mathrm{sgn}.
$$
This proves C-3.21 with the integral sign, for products
and the trivial system as well. All orders can equally
be read from the graded $C$ basis with the indicated
sign convention. Indeed $C_s$ multiplication has the
same off-diagonal edges on specialization by (H),
and the simple factors generate.
