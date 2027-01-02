# The parity obstruction on a single unitary fibre

[I37](unitary-columns.md) · [UJ1–3](../ac/unitary-parity.md) · [#562](https://github.com/jiajunma/unipotentrepn/issues/562) · [#321](https://github.com/jiajunma/unipotentrepn/issues/321)

## I52. The actual sheet and the primitive differential

Let $N=p+q$, with $\delta=0$ in the ordinary unitary row,
$\delta=1$ on the determinant cover in its genuine sector.
Use the ordered list of positive dual rows $c_i$. For a
nonzero simple in the packet [P10](../parabolic/ideals.md)
and [I40](packet-growth.md) give a nonzero fibre on a
signed top orbit for columns $c_i$. Its ambient quotient
is reduced there by P10. In the odd chain model each
rank of a graded power is fixed on the corresponding
signed orbit. These ranks distinguish those orbits and
their pairwise sums are fixed, so no such orbit can
specialize to a different one over the same top.
They are open there. The constant-rank chain sections
in [A2](../ac/linear.md) give smooth orbit coordinates
by factoring near the identity into a complementary
direction and a centralizer, as in [I44](open-fibre.md).
Here the compact matrices preserve the two grading
spaces. Lifts to the cover require only a square root
of a unit and have the same tangent spaces.

We verify the reversing operation of [I43](open-fibre.md).
The Cartan involution is inner on the complex algebra.
The antipode reverses PBW words and negates the letters.
Follow it by conjugation with the reversing permutation
matrix. Negative, diagonal, positive order is then
restored, with the pure Cartan polynomial changed by
negative reversal. This substitution fixes $\rho$.
By [I38](packet-growth.md) the shifted central character
therefore goes to the negative reversed list, which
is a permutation of the original list since every
$\rho_{c_i}$ is symmetric. The kernel is preserved,
and so is the greatest ideal by maximality. Thus I43
applies on the whole fibre.

Write $m_d^\sigma$ for the number of chains of length $d$
with **generator** sign $\sigma\in\{+1,-1\}$, and
$m_d=m_d^++m_d^-$. A commuting map to a chain of length
$l$ and sign $\tau$ has independent entries indexed by
$$
        \max(l-d,0)\le k<l,\qquad (-1)^k=\sigma\tau ,
$$
by applying it to the generator. Write $B_{d\sigma,l\tau}$
for this number. At the diagonal unit of a nonempty
primitive factor the adjoint trace on the stabilizer is
$$
 T_d^\sigma=\sum_{l,\tau} m_l^\tau
                   ( B_{l\tau,d\sigma}-B_{d\sigma,l\tau}).
$$
A target index contributes positively and a source
negatively. Both intervals have length $\min(d,l)$.
For even minimum the sign counts agree. For odd minimum
they can differ only if the longer length is even, in
which case just the interval starting at the positive
length difference starts odd. Thus
$$
 T_d^\sigma=
 \begin{cases}
 -\sigma\sum_{l<d,\ l\ {\rm odd}}(m_l^+-m_l^-)& d\ {\rm even},\\
 \phantom{-}\sigma\sum_{l>d,\ l\ {\rm even}}(m_l^+-m_l^-)& d\ {\rm odd}.
 \end{cases}
$$

The stabilizer projects onto the product of the primitive
general linear groups, by taking the bottom quotients
with signs adjusted by $(-1)^{d-1}$. Constant matrices
along the chains split this projection. Its kernel acts
by strictly weight-increasing differences from the
identity as in I44. The full determinant thus restricts
to the product of the primitive determinants to powers
$d$. Write $z^2=\det h$ on the cover. Dividing the fibre
by $z^\delta$ removes the kernel sign, so it descends to
the matrix stabilizer. Algebraically this descent uses
the invariant part of $A[z]/(z^2-\det h)$, which is $A$.
The derivative on each primitive diagonal unit becomes
$(T_d^\sigma-\delta d)/2$ by I43. It must be integral
by Laurent expansion on the diagonal torus. The kernel
and elementary unipotent groups act trivially by the
polynomial derivative argument of I44. Consequently
when the tests hold the only possible ungraded character
on each line is
$$
             z^\delta\prod_{d,\sigma}
                 (\det h_d^\sigma)^{(T_d^\sigma-\delta d)/2}.
$$
Only nonempty primitive spaces enter the product and
$z^\delta$ is omitted in the ordinary case. This proves
the necessary test even for a fibre of larger rank.
The formula also constructs the line on the stabilizer
when integral. It does not construct a pair.

## I53. The test on entire runs of equal heights

Read the two sums of I52 modulo two. Sign choices
disappear, so set
$$
 u_j=\sum_{l\le j,\ l\ {\rm odd}}m_l,\qquad
 v_j=\delta+\sum_{l>j,\ l\ {\rm even}}m_l .
$$
At every $d$ with $m_d>0$ the condition is $u_d=0$
for even $d$ and $v_d=0$ for odd $d$. Include $0$ as
an initial even index with $u_0=0$. For consecutive
indices $j<d$ in this list the height
$c_{j+1}=\cdots=c_d$ has multiplicity $d-j$.
Since $N=\sum l m_l$, its bad parity indicator is
$$
                   c_{j+1}+N+\delta=u_j+v_j .
$$
The component tested at $d$ has the same value as at
$j$, since the possible change at $d$ is in the other
component. If $d-j$ is odd, the two tests concern
different components, forcing both to vanish at $j$.
Hence every odd run is good. Conversely if every odd
run is good, induct on the index list. On an even run
the same component is tested and has not changed.
On an odd run both components agree at $j$ and the
previous test makes both zero. This proves equivalence
of the primitive integrality tests and paired bad
heights, with the precise bit of
[required](../../../CombUnipotent/CountingProof/AParity.lean).
For an odd total size in the genuine sector every odd
height is bad. Pairing would give even total size.

Write $b$ for the list obtained by halving each bad
multiplicity and $m=\sum b_i$. Removing two copies
of each $b_i$ shortens row number $j$ of the transpose
by $2\#\{i:b_i\ge j\}$. Thus the number $o$ of odd
rows is unchanged. Each odd chain contributes its
generator sign to $p-q$ and each even one contributes
zero. Existence of the observed top gives
$|p-q|\le o\le N-2m$, hence $p,q\ge m$. The shortened
list has an allowed signed diagram at $(p-m,q-m)$,
keeping generator signs on all surviving rows.
Rows that disappear had even length. At $N=0$ there
are no tests and the covering sector still prescribes
the action on the line. This gives the empty cases in
[I37](unitary-columns.md) directly. The upper bound in
the surviving cases is a separate assertion.
