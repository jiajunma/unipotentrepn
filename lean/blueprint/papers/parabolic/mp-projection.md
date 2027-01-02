# From the metaplectic Levi to the actual sections

[A-2.1](../THEOREM21.md) · [Group law J140–142](mp-phase.md) · [Compression J143–144](mp-levi.md) · [Real factors](compact-factors.md) · [#689](https://github.com/jiajunma/unipotentrepn/issues/689) · [#794](https://github.com/jiajunma/unipotentrepn/issues/794)

Use the complex structure and compact half determinant fixed
in (J177). For any real isotropic flag take $E$ in (J178)
for its largest member. The calculation works in residual
rank zero and on the negative determinant component of each
linear block.

## J145. A homomorphism on every upper matrix

The lifted projection and its kernel are explicitly
$$
 \begin{split}
         \Pi(p,\zeta)&=(a,g,\zeta\,r(D_p)),\\
            s(n)&=(n,r(D_n)^{-1})\qquad
                         (n\text{ in the matrix radical}).   \tag{J180}
 \end{split}
$$
By (J178) the first formula lands in (J179). It fixes
the entire diagonal preimage by J144. For two inputs
both $\Pi$ of the product and the product in (J179)
lie over exactly the same diagonal blocks by triangular
multiplication. Their sheet coordinates differ by a
continuous sign. To check this sign, for $t>0$ conjugate
each **matrix** by $\ell(t\,1,1)$. This multiplies
the two first off-diagonal blocks by $t$ and the last
corner by $t^2$. Keep the diagonal blocks fixed at
$t=0$. These are paths through upper symplectic matrices
to the diagonal ones. Along each path $p_t$ use the
sheet
$$
                  \zeta_t=\zeta\,r(D_p)/r(D_{p_t}) .
$$
It has the required square by (J178) and is continuous
through $t=0$. There the sign in the product comparison
is one since $\Pi$ fixes the Levi. This proves the
homomorphism property. It uses only continuous paths
of the displayed matrices, even on the determinant
minus component.

Now $\ker\Pi$ maps bijectively to the matrix radical by
the second formula in (J180). The inverse of that
bijection is smooth and multiplicative. On the matrix
radical the strictly upper part is nilpotent. The
binomial powers are polynomials in the exponent and
satisfy the group equations for every nonnegative
integer exponent, hence for all exponents. They obey
the addition law by the same two-variable polynomial
test. This supplies a square root in that radical.
The square of any
lift of this root equals the square of the lift in
$\ker\Pi$. Conjugation by any Levi element upstairs
commutes with this lifting by normality and uniqueness.
Thus Levi times lifted radical has inverse
$$
        (p,\zeta)\longmapsto
            \big(\Pi(p,\zeta),\
                       s(\ell(a,g)^{-1}p)\big),
                                                               \tag{J181}
$$
where the second entry is in the lifted radical.
The product of the factors projects to $p$ and has
the prescribed Levi projection. Two such lifts differ
by a deck element in $\ker\Pi$, necessarily the identity.

## J146. Refinement, differentiation and the two uses of the sign

For a flag first use the whole isotropic space as in
J143, then take the successive diagonal blocks $a_j$
of the upper linear matrix $a$ preserving this flag.
In the output of $\Pi$ keep $g$ and the single sheet
unchanged. This is again a homomorphism by (J179),
since $\det a=\prod_j\det a_j$. On the refined matrix
radical it singles out exactly one lift per matrix.
The binomial power argument of J145 applies to every
strictly upper block list. Applying the projections
one plane at a time gives the same result. Indeed
both maps fix the refined Levi pointwise and project
to the same diagonal matrix. On the full radical both
kill the prescribed squares, as the image of any lift
of the root lies over the identity there. These two
subgroups generate the refined parabolic by diagonal
extraction. Thus normalization in stages introduces
no new deck factor.

For a path through one put dots on its matrix
derivatives. The unprojected sheet has logarithmic
derivative $\mathrm i\,\operatorname{Im}\operatorname{tr}
(\dot C_p)/2$, by expanding the determinant at one
and dividing by its absolute value. The correction
in (J180) adds
$\mathrm i\,\operatorname{Im}\operatorname{tr}
(E^\dagger\dot B_p E)/2$ since $B_1=0$. Their sum is
$$
          \frac{\mathrm i}{2}\operatorname{Im}
                         \operatorname{tr}(\dot C_g).
$$
Indeed differentiate (J178), using that $\dot a$
is real. Equivalently differentiate (J179) near
the identity. In particular the radical gives zero,
and the linear sheet alone gives zero on the linear
Lie algebra. The **representation** of that linear
group can still have a nonzero differential. The
real modulus remains the separate positive scalar
of [J55–56](compact-factors.md).

An action of the diagonal preimage extends trivially
across the lifted radical by composition with $\Pi$,
and every action killing this radical factors back
in this way by (J181). In particular
every negative linear determinant is retained with a root
squaring to $-1$ as in (J179). The deck sign is evaluated
on the actual sections in J27 below.

## J147. The compact factor without choosing inverse sheets

For an arbitrary input $(x,\zeta)$ use the downstairs
upper factorization $x=p k_0$ of [J52–53](compact-factors.md)
with positive diagonal blocks. For a one-plane flag
the **actual** selectors are
$$
                 (p,r(D_p)^{-1}),\qquad
                 (k_0,\zeta\,r(D_p)).                       \tag{J182}
$$
The same holds for a longer isotropic flag using the
whole isotropic space in $D_p$. Indeed the linear
diagonal blocks have positive determinant and the
residual block is symmetric positive, so its linear
part is positive. The projected refined sheet has
square one by (J179). Set this sheet to one to obtain
the first selector. It is the canonical lift of J53
since all matrices on (J61) have these diagonal
conditions, and the projected sign starts at one.
The compact factor on the right introduces no correction
in (J177) since $W_{k_0}=0$. This proves both (J182)
and its compact square relation. The selectors are
smooth throughout each component. Any compact Levi
conjugation preserves the first selector by uniqueness
with projected sheet one, using J145–146 and the
compact Levi action on the positive residual block.
For the latter, the two outer corrections are one
because the conjugators are compact on the residual
space. Thus the equivariance is valid on both lifts.

For an input curve through one with derivative $X$
write $U,Z$ for the two matrix derivatives of (J63),
so $X=U+Z$. In compact coordinates $Z$ is skew
Hermitian and complex linear. The second sheet of
(J182) has derivative
$$
 \tfrac{\mathrm i}{2}\operatorname{Im}\operatorname{tr}
                    (C_X+E^\dagger B_U E)
              =\tfrac12\operatorname{tr} C_Z .               \tag{J183}
$$
Here the subscripts denote the same two real-linear
readings on arbitrary Lie matrices. Apply J146 to
the first factor. Its residual derivative is symmetric,
so the imaginary part of its linear trace is zero.
This proves the equality, also by direct differentiation
of the compact determinant square. Substitution with
$X=\operatorname{Ad}(k^{-1})A$ is precisely the compact
derivative for J57. No derivative of a locally chosen
sign contributes to (J183).

## J27. A common central involution on the actual sections

In type $M$ write $z',z_0,z''$ for the deck elements
of the smaller, extra linear and total groups.
On the compact Levi the determinant relation for
the square-root sheet of C8m gives the product map
$$
 ((g,\zeta),(a,\lambda))\longmapsto
          (\operatorname{diag}(g,a),\zeta\lambda)
$$
in the unitary compact coordinates, ordered according
to the blocks. Here the orthogonal compact block of
the real linear factor has determinant $\pm1$, and its
two lifts have $\lambda^2=\det a$. Thus $(z',1)$ and
$(1,z_0)$ both map to $z''$. The kernel consists of
the identity and $(z',z_0)$. This calculation concerns
the identity matrix on each block and is unchanged for
the full Levi preimage by J145–146. The two lifts over the
zero dimensional smaller block must be retained.
Commutation of the two product factors on the cover
holds by the block product and the kernel description
of J144. Hence on **any** extension through this Levi
both source deck operators are one central involution
$Z$.

For a section $f$ in the uninverted convention,
$$
    (\rho(z'') f)(g)=f(gz'')=f(z''g)=Z f(g).
                                                               \tag{J31}
$$
The modulus on this element is one, and changing a Levi
representative by $(z',z_0)$ has trivial action. Inverting
the argument yields the same identity, since $Z=Z^{-1}$.
Put $p_\pm=(1\pm Z)/2$. The images are closed because
they are kernels of the complementary projections,
and addition has continuous inverse $(p_+,p_-)$. Acting
pointwise by these projections preserves compact smoothness
and covariance by commutation. Thus the two summands
of the induced section space are exactly the normalized
inductions with values in the corresponding two summands
of the source. Conversely their sum reconstructs every
section. The projections commute with both the constant
and slope operators of (DC3d) and with evaluation and each
coordinate derivative. They preserve the source
filtration induced by a compact-stable generating span and every compact-stable filtration on
the smaller and target sides, because the deck element
belongs to the respective compact groups. They preserve
the intermediate lattices as well whenever stability
under the full compact is imposed.

The positive deck action descends uniquely along the matrix
projection, since the two possible lifts differ by an
element acting trivially. Local continuous sections of
the cover give continuity of the descended orbit maps.
The negative deck action is genuine, including when its
space is zero, by the definition in
[IntegralTenGenuine](../../../CombUnipotent/Analysis/IntegralTenGenuine.lean).
This identifies the abstract [central_parts](../../../CombUnipotent/AC/ReesPartsTheorem.lean)
on this induction with **the same** decomposition on
the inducing data. It requires no global section of
the cover and no choice between the two signs.
Outside type $M$ no sign decomposition is needed.

For the prescribed genuine application in I116 and I132
take $\lambda\operatorname{sgn}(\det a)^e$ on each linear
preimage and a genuine residual representation. The kernel
of the product map consists of tuples of deck signs with
product one. Thus each such tuple acts trivially and each
single deck element acts by $-1$. This holds also for the
residual two-point group. The coordinate choice in I143 is
preserved under refinements by J146. At (RB6) use the
prescribed matching scalar and the inverse root on the
opposite block. The diagonal sign cancels there before
imposing either covariance. It gives no additional
multiplicity in (DC3b) or (DC3j).
