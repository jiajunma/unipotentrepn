# The geometric application to doubling

[JAMS pp. 69–71](https://doi.org/10.1090/jams/1082) · [fiber calculation for Proposition 10.5](../../../../papers/BMSZ_JAMS_review.tex#L576) · [#692](https://github.com/jiajunma/unipotentrepn/issues/692) · [#356](https://github.com/jiajunma/unipotentrepn/issues/356) · [T1–T6](../ac/doubling.md) · [actual induction](one-plane.md)

## V8. The orbit and the quotient group

Use the corrected (4.12), (4.13), (4.16) and (4.18). In T1
the quotient $U_x=W/\ker x$, with form $B_W(u,xv)$ and the negative
grading, works for **every** $x$ in the target slice. Nilpotence
first matters when we ask for a partition. Projection off the
radical of the image preserves the pulled-back form, so leaves
the first product unchanged. All resulting nondegenerate
representatives over a fixed $x$ differ by a source isometry.
Transport between two points of the orbit uses the target group.
This proves the single orbit claim with all components. The
ungraded argument gives the same statement for (4.17).

This gives a well-defined descent (4.15). We verify the exact
sequence in Lemma 4.3 on algebraic groups. The action of
$(K_W)_x$ on $U_x$ is regular. Choose a fixed linear section
of $W\to U_x$ and compose with the given matrix and projection.
On the matrix groups the joint stabilizer consists of $k$ on the
target and the direct sum of its transported operation on $jU_x$
with any graded isometry on $D=(jU_x)^\perp$. This parametrization
and its inverse use only restriction to fixed subspaces and matrix
products. It works over every complex algebra, using the fixed
splitting, since a matrix preserving the form and fixing one
nondegenerate summand preserves its complement. Thus projection
is onto with kernel precisely the entire group on $D$. On the
specified covers first include the target sheet in $k$. The
source lift, when needed, adds one equation $z^2=u$ for the
determinant unit of the source block. It is finite free of rank
two with invertible derivative. Hence the projection remains
surjective and faithfully flat, with kernel the full preimage
of the group on $D$. This verifies the quotient used to descend
the coinvariants, also when $U_x$ or $D$ has dimension zero.

For nilpotent $x$, T2 deletes the bottom of every chain before
adding the complement in length one. In the ungraded problem
the remaining dimension is $d=\dim V-\operatorname{rank}x$,
which proves both directions of 4.4. In the graded problem it
suffices to check that **both** remaining dimensions in (9.14)
are nonnegative. If the multiplier of the source form is negative,
the two ambient dimensions are equal and so are the two used
dimensions by perfect pairing. The two remainders are therefore
equal. For positive multiplier and alternating form each used
and each ambient dimension is even, giving even remainders.
In the symmetric case there is no further constraint. In each
case one can choose the required complementary form and transport
to $V$ by graded congruence. This proves the sufficiency in 9.2
without assuming the existence of a compatible lift.

## V9. The actual input and the four identities

Take a good descent in Definition 10.1 with $N=|s|\ge2$ as on
p. 70. Fix $s'$ and the bounded input $\pi'$ with its specified
Levi extension, genuine for $s'$ of type $\widetilde C$.
For an intermediate signature $u$ of the given type and size
let $D_u$ denote the first geometric lift and $L_u$ the second.
Write $P_u(A)=\operatorname{wk}(L_uD_u A)$ on the source group
of (4.9), and take
$$
 A=\operatorname{AC}_{\mathcal O'}(\pi'),\qquad
 B=\operatorname{wk}\bigl(\operatorname{AC}_{\mathcal O''}
                  (\operatorname{Ind}^{\rm norm}\pi')\bigr).
$$
With $S_{\star,N}$ the full list (7.19), the four conclusions are
$$
\begin{array}{c|l}
 \star &\text{equality}\\ \hline
 B,D&\displaystyle\sum_{u\in S_{\star,N}}P_u(A)=2B\\
 C,\widetilde C&P_s(A)+P_s(A\otimes\det)=B\\
 D^*&P_s(A)=B\\
 C^*&\displaystyle\sum_{u\in S_{\star,N}}P_u(A)=B .
\end{array}
$$

By B2 and N3 the compact-finite source has the same symbol as
the zero linear section of its joint module. Restriction from
the full compact Levi stabilizer gives precisely the source
stabilizer action, since the smaller group embeds and the
variables of the other block kill the symbol. On a finite
central splitting the same comparison is valid on each
summand. Every layer therefore has the central sign of the
given action on that summand. In the metaplectic source case
the prescribed sign cancels the source deck sign of the first
vacuum. If the intermediate is metaplectic, the first vacuum
supplies its sign, which cancels in the second step. Thus all
inputs lie in the matching sector used in T6.

Twisting by the orthogonal determinant in the second row
preserves the same good filtration, since the determinant
has zero derivative and acts by scalars. It tensors each
fibre by its stabilizer restriction. In particular it is the
second input in T4 even when the two pair modules happen to
be isomorphic. The extension used on the right is the given
extension of $\pi'$ in every row.

For each source orbit take each actual layer fibre. T1–T3
give all possible two-step incidences. Compute the second
kernel first by $gg^*=f^*f$ as in T5. T4 then counts the
incidences and the ranks on **each final orbit**. For $B,D$
it gives both intermediate signatures there. For $C,\widetilde C$
the two determinant terms give twice the rank in excess zero
and the complementary eigenspaces in excess one. For $D^*$
the unique split is equal and for $C^*$ every even split is
read separately. This gives T6 by the signed induction table.
All maps are additive because the kernel coinvariants are
exact. T3 proves the full dimension and parity conditions of
9.5. Its corrected (9.38) identifies the signed induction of
$\operatorname{wk} A$ with $B$ for this very representation.
Substitution gives the displayed four equalities, with zero
terms for missing source or target orbits. No condition on the
dimension or admissibility of a stabilizer fibre was used.
