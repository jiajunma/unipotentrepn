# Positive unitary columns without a classification of lifts

[Theorem 2.1](../THEOREM21.md) ·
[Convention A08](../../../../papers/BMSZ_JAMS_correction.tex#L283) ·
[The positive integral](../../src/chapters/written_unitarylift.tex) ·
[The count](../../src/chapters/written_unitarycount.tex) ·
[#321](https://github.com/jiajunma/unipotentrepn/issues/321) ·
[#410](https://github.com/jiajunma/unipotentrepn/issues/410)

Take an ordinary unitary group or the genuine sector of the
determinant cover. All pairs use the full compact group.
Use $m_F$ for the weak coefficient at a top signed diagram in
the specified bound, with every normal layer included. Thus
$m_F$ is nonnegative and additive on short exact sequences by
[B4–6](../ac/cycles.md). We write $(F_j^+,F_j^-)$ for the
numbers of **generators** of chains of length $j$ of each grade.
Their successive grades alternate. In $F^-$ remove the kernel end
of each chain. A surviving generator retains its grade.

## I33. A rank inequality from the leading relations

Let $W,V$ have dimensions $n,N=n+k$, $k>0$. Give their groups
bits $N,n$ modulo two respectively, with a nontrivial kernel
required to act by its sign. Use $gTh^{-1}$ on complex
$\operatorname{Hom}(W,V)$, or $g\otimes\bar h$ with conjugation
on the second sheet as in A08. Let $M$ be an admissible
finite-length input bounded by columns $c'$ with $c'_1\le k$.
The empty list has first column zero. For **any** quotient $L$
of the balanced polynomial pair $\mathcal A(M)$ of
[H1–3](../counting/unitary.md), including zero, we have the
bound $(k,c')$ and
$$
        m_F(L)\le
     \begin{cases}
       m_{F^-}(M)&\text{if }F^-\text{ has the signature of }W,\\
       0&\text{otherwise}.
     \end{cases}                                               \tag{I33}
$$
Here and below the space and the operator on the right are
read in the original signature order.

Indeed, with $P=\operatorname{gr}M$, (33) in H3 is a
**surjection** onto the output symbol, also after passing to
$L$ with the image filtration. The source is
$$
 \big(\chi\otimes\mathbf C[A,B]\otimes_{\mathbf C[\mathfrak p_W]}
                 P\big)^{K_W},
 \qquad x=AB,\quad y=BA ,
$$
where $B:V\to W$ is even and $A:W\to V$ is odd.
The sign in the second equation comes from the two summands
of the leading diagonal relation $-BA+y=0$. Here $K_W$ denotes
the complexified compact group. The kernel character in
$\chi$ cancels that on $P$. The rank inclusions for
$x^{j+1}=A y^j B$ and finiteness are those of H3. We compute
the top ranks of the **source** of this surjection.

At a top $x$, $\operatorname{rank}x=n$. Every factorization on
this open set has $A$ injective and $B$ surjective, with
$\ker B=\ker x$. Hence $W$ has the graded dimensions of
$V/\ker x$. For a mismatch the open over this orbit is empty.
Equivalently a full minor in a grade with too few intermediate
indices vanishes identically. Otherwise choose a graded
coordinate subspace $U$ complementary to $\ker x$ and a fixed
graded complement $U'$ to $U$ in $V$. Choose the pivot rows
on which $x|_U$ is invertible as a map to its selected coordinates.
Use the corresponding open set. Then $B|_U$ is invertible
since the chosen minor is the product of the two square minors.
Use it as a frame and identify $U$ with $W$, giving
$$
 B=(1,B_1),\qquad A=\binom{A_0}{A_1},\qquad
 x=\begin{pmatrix}A_0&A_0 B_1\\ A_1&A_1B_1\end{pmatrix},\qquad
 y=A_0+B_1 A_1 .                                                \tag{I34}
$$
These are ring identities. Recover $A$ from $x|_U$ and $B_1$
from the selected rows by the pivot inverse. All further
columns are forced by the vanishing Schur complement, since
the $(n+1)$-minors vanish identically on factorizations.
In particular this describes the coordinate algebra of the
image on the pivot open even with module coefficients.

Keeping the frame gives a product with the two general linear
groups acting on the graded pieces of $W$. After cancellation
of the two kernel actions the twisted coefficient is an
ordinary rational module on this frame group. Its invariant
sections on the product identify by evaluation at the identity
frame with the coefficient module on (I34). In the other
direction transport the value by the frame action. These
maps are regular since every coefficient has finite span and
the inverse frame has the pivot denominator. Localizing
before invariants gives the same result since the pivot is
invariant and compact averaging commutes with its powers.

In (I34) replace $A_0$ by $y-B_1 A_1$. Before inverting
the pivot this is a polynomial change with independent
variables $y,A_1,B_1$. Consequently pullback from the
middle matrix is polynomial extension and localization.
Both are exact. Filter $P$ by powers of the ideal of its
reduced rank bound. Near $F^-$ each layer is locally free
on that orbit, of the rank entering $m_{F^-}(M)$. On the
chart the inverse image of this reduced orbit is reduced
by the polynomial description. It is precisely the open
part of $F$. Indeed $B$ identifies the induced operator
on $V/\ker x$ with $y$. Its chains recover the lengths and
generator signs of all rows of $x$ of length at least two,
and the signature of $V$ forces the remaining rows of
length one. This proves the assertion also on coordinate
rings by the radical test. Thus pullback and the vacuum
line preserve the contribution of every layer. Their sum
is the claimed upper bound by additivity for the surjection.
For $n=0$ use the empty pivot of determinant one, the
one-point middle matrix space and the same kernel cancellation.
No equality of the two graded modules in (33) is needed.

## I34. One double lifts a specified signed diagram

Assume that $M$ is realized on the compact-finite vectors
of a unitary action of the prescribed group of $W$, with
the dense invariant test space, seminorms and coefficient
bound (UT4) of [chapter 35](../../src/chapters/written_unitarylift.tex).
Suppose the preceding width $k'$ satisfies $0\le k'\le k$,
and that $M$ has a single top $E$ of rank one. Fix an
alternating signed diagram $F$ with $F^-=E$, columns
$(k,c')$ and signature that of $V$. We prove that the
**first positive integral quotient** at this signature has
a single top $F$ of rank one, and is an allowed input for
any next width at least $k$.

First form the tests at every signature of dimension $N$.
By [AP3–5](../ac/unitary-integral.md) take the radical
quotient for the semidefinite integral and complete it.
For the first and second steps the widths are both $k$.
The absolute estimate is on the representatives before
taking the radical. In the first integral the two squared
coefficient bounds after Haar have margins $2(2i-1)$ and
$2(k-k'+1)$, $i\ge1$, both positive. For the bound at a
translate, writing $R=v_1$, the exponent in $u_i$ after
subtracting $2\sum_{j>i}v_j$ is at most
$-2i(u_i-R)_+$ since $k-k'\ge0$. Integrating its polynomial
factor costs only a power of $1+R$. Adding back all the
subtractions and $-n\sum_jv_j$ gives (UT6), which is
(UT4) with $N,k$ in place of $n,k'$. This proves both
the estimate for the new test quotient, by taking infima,
and absolute integrability for applying the same argument
to the next original tensor. There is no strict inequality
between consecutive widths. Empty radial lists incur no
cost. Compact projections preserve the test space. Indeed
they act on the outer Schwartz factor of each representative.

Let $L_V$ and $L_{Z,V}$ denote the compact-finite parts after
one and two lifts, respectively. The polynomial tensors are
dense by Gaussian approximation on the new factor and
compact approximation on the preceding tests. Their image
is stable under the large compact group. By H3 it has finite
multiplicities as a quotient of the balanced pair, since
the pairing kills the compact differences and diagonal Lie
images. Thus applying a compact type projection to this
dense image gives a closed finite-dimensional space and
fills the whole corresponding type in the Hilbert completion.
The orbit derivatives agree by the same absolute estimate
on Schwartz derivatives. This proves the required quotient
statement twice, allowing zero as an intermediate output.
In particular I33 applies at both steps.

Adjoin $k$ hyperbolic planes to $W$ to form $Z$.
Its size is $n+2k$ and its bit is $N\bmod 2$. Thus the
two successive Hom actions use the same group at $V$
since $n+2k\equiv n\bmod2$. Apply
[(UT7)](../../src/chapters/written_unitarylift.tex)
to this single input. The square Gram integrals give a
positive scalar per signature and the conull flag pairing
identifies the orthogonal sum with the normalized induction
from $W$ and the trivial linear character. Taking compact
types gives a pair identity by the preceding projection
argument on the left and [D3](../counting/positive.md) on
the right. In particular **all** signatures are included.
Linearity of the argument allows the zero representation.

Add one kernel letter to each of the $k$ rows of $F$.
The resulting $D_F$ has generator counts $(0,F_1,F_2,\ldots)$
and columns $(k,k,c')$. Its signature is that of $W$ plus
$(k,k)$, since it adds two letters to each of $k$ rows
of $E$ padded with zeros. On the induced side use
[AI5](../ac/type-induction.md) at width $k\ge c'_1$.
Each extended row of $E$ keeps its generator, and the
new length-two rows have the signs $F_1$. This gives
coefficient one at $D_F$. On the other side of (UT7),
I33 forces $m_{D_F}(L_{Z,V'})=0$ unless $V'$ has the
signature of $D_F^-=F$. There is only one summand of
that signature. Hence
$$
  1=m_{D_F}(L_{Z,V})\ \le\ m_F(L_V)\
                         \le\ m_E(M)=1 .                        \tag{I35}
$$
All coefficients are at the same bound on the relevant
space. A second contributing first top at this signature
would have the same shortening $E$. Its rows of length
at least two would coincide with those of $F$. Its rows
of length one are then fixed by the two signature indices.
This proves uniqueness of the top and nonvanishing of the
first positive pair. When $k=c'_1$ there are no new length-two
rows in the double. For $W=0$ all $k$ final rows have
length two. The same argument applies at both endpoints.

## I35. Positive models in the good rows

Fix the central character given by the multiset of strings
$\rho_h=((h+1)/2-j)_{1\le j\le h}$ over column heights $h$.
For a good list $c$, all its positive heights satisfy
$h\equiv \sum c_i+\delta\bmod 2$ where $\delta$ is the
given bit. Take **any** alternating signed diagram $F$
with these columns and the required signature. Delete the
kernel end of every nonempty chain until none remain.
At each deletion $k=c_1$, $n=N-k$, so the bit of the large
group is $n\bmod2$ and the smaller bit is $N\bmod2$
because the common height parity is unchanged. This last
rule specifies the character even for an empty tail.
For an initially empty problem take the bit of the
problem itself.

Rebuild in reverse. The seed is the indicated one-dimensional
character of the trivial group or of the two-point kernel
at zero, with width zero and rank one at the empty diagram.
At each stage the preceding width is the first tail column
or zero, at most the new width. Use I34 for the signed
extension that was just removed. It propagates the test
space and the coefficient estimate and gives a positive
pair of finite length with that one top of rank one.
The shifted scalar character is obtained by adjoining
$\rho_k$ by [H2](../counting/unitary.md). In particular the
antipode from moving the small letters cancels the negation
in the polynomial transfer. The lower endpoint retains its
kernel sign by the vacuum rule in H1. Even when $W=0$, the
oscillator sign on the small kernel at odd $N$ cancels
the genuine seed, so the average over that kernel is nonzero.

By [the top test J2](../counting/linear.md) and the transpose
bound for this exact parameter, every simple factor contributes
a positive top rank and belongs to the packet. Total rank
one therefore gives simplicity of this positive pair.
The completion is irreducible by projecting closed invariant
subspaces onto the compact types. Distinct diagrams give
different pairs because their unique nonzero top coefficients
are different. This induction constructs one positive pair per
diagram. It has used neither an exhaustion theorem at a smaller
signature nor a comparison of completed Schwartz coinvariants.

## I36. The scalar flag and its inverse on signed tops

Write $c_g$ for the good sublist. Assume the bad list consists
of pairs of identical heights $(b_j,b_j)$, $b_j>0$, and put
$m=\sum_j b_j$. Suppose $p,q\ge m$. Start with the positive
model of I35 for a signed diagram $E$ of columns $c_g$ at
signature $(p-m,q-m)$. The bit stays fixed since the discarded
size is $2m$. At each height $a=b_j$ add $a$ hyperbolic
planes and use normalized induction from the previous
model and the trivial character of the corresponding
$\mathrm{GL}_a(\mathbf C)$ factor. Equivalently use the
refined flag by induction in stages. On the determinant
cover the Levi coordinates are
$$
 (h,g_0,z_0)\longmapsto
 \big(\operatorname{diag}(h,g_0,h^{-\dagger}),
                       z_0\det h/|\det h|\big),
 \qquad z_0^2=\det g_0 .
$$
This follows by squaring. The phase is multiplicative and
dividing by it gives the inverse lift. Hence the only deck
action is the residual one even at residual size zero.
In particular the linear character in these coordinates
is still trivial. Without the cover omit the last coordinate.

[D3](../counting/positive.md) gives the positive norm on
the specified compact model and identifies its compact-finite
pair. Smoothness on each finite type and admissibility allow
another induction. By [J1](../counting/linear.md) the scalar
parameter acquires two copies of $\rho_a$, since the two
complexified linear factors have the trivial infinitesimal
character and negating and reversing the string preserves it.
This is the desired parameter even at a singular weight.

At each insertion apply [AI2–5](../ac/type-induction.md)
and [L4](../parabolic/linear.md). The bound has an additional
two columns of height $a$ sorted into the list. On top
diagrams lengthen the $a$ longest rows by two, padding with
zero rows if necessary, retaining the generator signs.
All choices among ties and of either generator on a new
even row occur. In particular there is at least one choice.
In reverse, each of the extended rows is strictly longer than
every unchanged row because it was at least as long before
the insertion. Thus the first $a$ rows are intrinsic in
the result and deleting their last two letters recovers
the preceding signed diagram. This proof of uniqueness
also applies at each intervening bound, so no two starting
diagrams share an output. Equivalently the final lengths
are $d_i=a_i+2\#\{j:b_j\ge i\}$ for the padded starting
lengths $a_i$. A tie in $d_i$ forces ties in both summands.
The two added letters have opposite signs in every row.
The operation therefore gives exactly the required signature.
The empty flag is the identity.

The resulting column is a nonzero positive finite-length
pair bounded by the transpose shape for the final character.
J2 applies to this parameter and bound. In particular every
simple constituent is in the required packet and has a
nonzero top coefficient. The proof has used only scalar
characters on individual linear blocks.

## I37. The exact use of the competitor bound

Here is the interface with the upper bound. For an input
of size $p+q$ and bit $\delta$, take the bad heights to be
those not congruent to $p+q+\delta$ modulo two. We need
just the following conclusions.

* There are no competing simples if some bad height has
  odd multiplicity or if the paired list fails $p,q\ge m$.
* Otherwise the number of competing simple **pairs** is
  at most the number of signed good diagrams at
  $(p-m,q-m)$.

The first follows from [I52–53](signature-obstruction.md)
on one nonzero top. [I54–66](arrow-opens.md) supply two
separate open tests. [I67–70](arrow-rank.md) give the
rectangular rank test and the two domain actions.
By [I71–76](unitary-upper.md) these yield the second
conclusion by injecting the competing classes into the
same signed set. This is the bound of
[(UC10)](../../src/chapters/written_unitarycount.tex).

For comparison with the finite painting count, use
the following identification.
In a row of odd length, after the even dotted prefix there
is one $s$ for a minus generator or $r$ for a plus generator.
In an even row use all dots for minus or terminal $sr$ for
plus. These are forced by the two unrepeated terminal
letters and even dot rule. In ties put minus first, as
forced by the prefix shapes. Between unequal sizes the
dot prefix of a longer row has at least the shorter dot
length, and the prefix including $s$ has at least the
shorter such length. This follows since each length drops
by at most two for dots and by at most one upon omitting
$r$, with the dot lengths even. Thus all and only the
allowed paintings result. A row contributes equally to
the two indices except for the extra generator sign in
odd length. This also treats the empty painting and
the zero-dimensional covered sector. At odd total size
on the cover all good heights are even, so the bad total
would be odd and pairing is impossible.

Select one constituent per column in I36. This needs no
choice for an empty list of columns. If two selections
were isomorphic their common nonzero top coefficient
would occur in both columns by additivity, contrary to
I36. The injection from the diagram set into the packet
and the reverse cardinal bound imply exhaustion. A
constituent inherits positivity directly. In each finite
compact isotype of the model the orthogonal complement
of a submodule splits it, and the algebraic direct sum of
these complements is stable under each real Lie letter
by skew symmetry. Thus the chosen subquotient is isometric
to a subpair with its restricted positive form. Integrate
by [I5](polar.md) if a separate irreducible Hilbert model
is wanted. This proves positivity for both unitary rows
without using the mixed induction bijection or the full
comparison of histories in A-12.5.
