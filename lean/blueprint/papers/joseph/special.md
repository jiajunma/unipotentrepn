# The special type in the moment of a double cell

[Counting v4, pp. 22–24](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=22) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721) · [#722](https://github.com/jiajunma/unipotentrepn/issues/722) · [#723](https://github.com/jiajunma/unipotentrepn/issues/723) · [#800](https://github.com/jiajunma/unipotentrepn/issues/800)

The two first degrees to compare are the order of the
generic degree in [U5](leading.md) and the least symmetric
degree in [L10](lines.md). We compute the first nonzero
polynomial action of a single signed basis element. The
calculation uses [J5](local.md) on the two outside maps and
[V6](relative.md) on the operator between them.

## X1. Closing the two outside variables

Use the notation of [H4](hecke.md) over the reals.
Let $B=B_x$ and write $B^{\rm op}$ for the same graded
space with the two polynomial actions exchanged, so this
is a summand for $x^{-1}$ by H8. Let $q^r,q^l$ be the
perfect right and left forms, related by (R).
There are homogeneous bimodule maps of degree zero
$$
 R\xrightarrow{\eta}B\otimes_R B^{\rm op}
                      \xrightarrow{\epsilon}R .
$$
For a homogeneous right basis $b_i$ of $B$ let $b_i^*$
be the right dual basis for $q^r$. Use
$\eta(1)=\sum_i b_i\otimes b_i^*$ and
$\epsilon(b\otimes c)=q^l(b,c)$. The right-module
tensor with its dual identifies the middle space with
right endomorphisms by $b\otimes c\mapsto
(u\mapsto b\,q^r(c,u))$. The displayed tensor represents
the identity. The two outer actions correspond to
composition with left polynomial multiplication on the
two sides by self-adjointness, so the tensor is central.
The other map is balanced because right polynomials are
self-adjoint for the left form. Both maps are nonzero by
the basis description and perfection.

For $f\in R$ let $M_f$ multiply in the middle. Put
$T_x=C_x(1)$ in the ordinary group algebra and write
$\varepsilon(w)=(-1)^{\ell(w)}w$ for the sign automorphism.
Then
$$
                      \epsilon M_f\eta(1)=\varepsilon(T_x)f. \tag{P}
$$
To see this, extend to rational functions. Different
graphs are orthogonal for both forms. On graph $u$,
convert the right pairing matrix $Q$ to left scalars
by $u$. The tensor for the identity has inverse matrix
$u(Q)^{-1}$ in these coordinates. The evaluation matrix
is $(-1)^{\ell(u)}u(Q)$ by (R), and the middle multiplier
is $uf$. Contraction gives the trace of the identity on
this graph times $(-1)^{\ell(u)}uf$. Its dimension is
$h_{u,x}(1)$ by H2 and H9. This proves (P) in the
fraction field and therefore over $R$. In particular
no common normalization of the left and right forms
on the different graphs can be dropped from this step.

## X2. The least degree of the action

Decompose $B B^{\rm op}$ as a graded sum of $B_z(j)$.
The multiplicity is $[v^j] f_{x,x^{-1}}^z$ by V1.
A map from the unit into this summand of degree zero
has underlying degree $j$ on $B_z$. Its minimum
possible value is $\Delta(z)$ by (F) for $\Delta_1$,
since the unit has that graph. Yet
$$
                    j\le A(z)\le\Delta(z).
$$
Consequently only $B_d(a)$ can receive $\eta$, for
$d=d(x^{-1})$ of U1 and $a=A(d)=A(x)$ by U2.
There is exactly one such copy, and the dimension of
the space of possible maps is one, since the independent
lowest generators are counted by $[v^{\Delta(d)}]h_{1,d}=1$.
The opposite calculation uses adjunction on $B_z$
and $-j\le A(z)$ by symmetry. It shows that only
$B_d(-a)$ can contribute to $\epsilon$, again once
with a one-dimensional space of maps. The two maps in
these positions are nonzero by X1, for any fixed
graded splitting.

If $f$ is homogeneous of ordinary degree $k$, the
component of $M_f$ from $B_d(a)$ to $B_d(-a)$ has
degree $2k-2a$ on unshifted modules. For $k<a$ this
vanishes by H9. For $k=a$ take $f=\rho^a$ for the
strictly dominant linear form of V6. That component
is now a nonzero scalar: it is the map between the
two one-dimensional multiplicities in V6. Hence the
composition (P) is a nonzero scalar times a composition
of the two nonzero minimal maps through the unshifted
$B_d$. It is nonzero by J5. This covers $a=0$ as
well, with $\rho^0=1$. We have proved
$$
      \min\{k:\varepsilon(T_x)\text{ acts nontrivially on }
                         R^{\rm pol}_k\}=A(x).                \tag{M}
$$
Here $R^{\rm pol}_k$ has ordinary polynomial degree $k$.
The result persists over the complex numbers by extension
of the real matrices. The argument uses a single nonzero
scalar block of the gap operator. The dimension of the
entire product in that degree is irrelevant.

## X3. The independent label and the entire double quotient

Let $D$ be any double cell in the paper. Intersect with
the integral group algebra as in L9 and choose $c_u$
in the intersection. By H11 this element is
$(-1)^{\ell(u)}\varepsilon(b T_{bu})$ with $b$ longest
in $H$. The extra left group element and scalar are
invertible. The symmetric powers in (3.17) agree with
the polynomial action of X2 via the invariant form of
L10, including fixed directions. Pure powers span
each such power by comparing coefficients in the
power of a linear combination in characteristic zero.
Thus the first nonzero moment, equivalently the first
nonzero matrix of $c_u$, has degree
$$
                             m_D=A(bu).                       \tag{D}
$$
The equality holds throughout the ambient cell by L9.

The right types in the quotient for $D$ are exactly
the ordinary types of the $C$ cell of $u$ in U4.
Indeed H10 and H11 give the dual quotient with the
same index set, all the integral types are self-dual
by I5, and L9 extends the left action to the ambient
group without changing this list. Therefore (G) says
that the order of the generic degree of **each** such
type is $A(bu)=m_D$. On the other hand, by L9–L10
exactly one type $S_D$ of the entire principal span
has least symmetric degree $m_D$, it occurs in the
quotient, and every other type of that span has
strictly larger least symmetric degree. The independent
degree test of U5 gives exactly one special type in
the quotient, namely $\sigma_D=S_D$. Each ordinary
type lies in exactly one quotient by I5, so $D\mapsto
\sigma_D$ is a bijection onto the special types.

Now (3.19) has image $j_H^W\sigma_D\otimes\sigma_D$
by L10, with the stated strict inequality on the whole
span. The bimodule, with inverse right multiplication,
is
$$
 \bigoplus_{S\approx\sigma_D}
                      \operatorname{Ind}_H^W S\otimes S
$$
by I5, including all other types. This proves C-3.22(a)–(c)
and gives the label of C-3.23 without defining special
representations by (3.19). No distinction between
classical and exceptional integral systems is required.

## X4. Individual lines and the Goldie rank representation

For C-3.24 use the left-cell lines of L7. Their simultaneous
independence at degree $m_D$ holds before naming any
special type. The row-space argument in L9 identifies
their span for $D$ with $S_D^*$ and the left translation
in L9 does not duplicate a line or a cell. Thus they
form a basis of the unique copy of $\sigma_D$ by X3
and self-duality. Each $p_L$ in the paper is a nonzero
representative of the corresponding line by C-3.8
and C-3.12, so the independent choices of scale do not
affect this conclusion.

For a dominant $\nu$ and primitive ideal $I$ at its
character, C-3.17 gives the unique surviving left cell.
Its containing double cell $D$ is unique, and X3 supplies
its special type. This is exactly $\sigma_{\nu,I}$ of
C-3.25. Several left cells may belong to the same $D$.
No injectivity of the map from primitive ideals to
special types is needed.

## X5. The orbit at the actual parameter

For any special $H$-type take its inverse image $D$ by
X3. The polynomial Springer correspondence of S11–S12
gives a unique orbit with representation $j_H^W S_D$,
using a regular dominant point of the coset for existence.
Thus the orbit of (3.15) is defined and has dimension
$2(N-m_D)$, $N$ the ambient number of positive roots.
For $I$ as in X4, S12 applied at the given $\nu$ gives
the closure of the orbit with this same label. Since
$j_H^W S_D=j_H^W\sigma_{\nu,I}$, one obtains
$$
                   \operatorname{AV}(I)
                       =\overline{O_{\sigma_{\nu,I}}}.
$$
This is C-3.26, including singular dominant parameters.
The comparison at a singular point uses the common
nonzero moment of O9 on the actual primitive quotient.
It does not assume invariance of associated varieties
under translation to a wall.
