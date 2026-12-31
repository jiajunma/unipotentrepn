# From coherent multiplicities to painted pairs

[Counting v4, Definitions 2.8 and 2.24, §§8.4 and 10.1](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=58) · [C05–C06](../../../../papers/BMSZ_JEMS_correction.tex#L305) · [Even calculation](../../../../papers/BMSZ_counting_D.tex#L426) · [#776](https://github.com/jiajunma/unipotentrepn/issues/776) · [#777](https://github.com/jiajunma/unipotentrepn/issues/777) · [#784](https://github.com/jiajunma/unipotentrepn/issues/784)

Use [R1–R7](cartans.md) for the actual Cartan modules
$C_b,C_g$, [I1–I6](labels.md) for the labels and
[T2–T5](blocks.md) for the groups. A full signed label
$E(L,R)$ has its odd coordinates on the **right**.
Here $M$ denotes the metaplectic group. In a picture or
an ordered pair of strings, use the order of letters
$\bullet,s,r,c,d$. Dots on the two sides occupy the same
set of boxes, including in C-8.5. Write $P_b$ for the
corrected bad painting count and $P_g(S)$ for the count
at the fixed residual form with the ordered good label for
the primitive selection $S$. This includes the choice of
$B^+$ or $B^-$ when required. Put $P_g=\sum_S P_g(S)$
over all selections before the possible quotient. We begin
in the range of (6.17) and (6.18).

## U1. Ordered strip counts

For representations of signed groups use the product given
by inducing their external tensor product from disjoint blocks.
For ordered labels this is ordinary symmetric group induction
on the left diagrams and on the right diagrams independently.
To see it, take the eigenspace of the coordinate signs for
a fixed subset $A$ of negative letters. An inducing coset is
a decomposition into the specified labeled blocks. Only
decompositions meeting $A$ in the prescribed right sizes
contribute. The stabilizer of $A$ permutes these decompositions
transitively. At one of them its intersection with the block
group is exactly the two Young subgroups on $A^c,A$.
On this intersection the fiber is the external product of
the indicated Specht representations. Translating the fiber
gives the two claimed induction spaces. Extracting a simple
by its subset space is valid by [B3](../joseph/signatures.md).
In particular there is no coefficient counting the choices
of actual subsets. This argument applies to any number of
blocks including empty ones.

The trivial character of $B_h$ places a row of size $h$
on the left, $\epsilon$ places it on the right. Twisting
these by $\pi$ gives the corresponding columns, so $\det$
places a column on the right. Induction of the trivial or
the sign character from $\mathfrak S_h$ to $B_h$ instead
gives all divisions of $h$ into left and right rows or left
and right columns respectively, once each. Indeed restriction
of $E(L,R)$ to permutations is the induction from the two
permutation groups of the Specht factors, by the transitive
subset description. Frobenius reciprocity tests the trivial
or sign character on each factor separately. These are the
last two rules of (8.16). The paired rule is
[I4](labels.md#i4-which-diagonal-half), with the indicated
embedding for direct even induction.

Induction in stages follows by multiplying group-algebra
factors in the tensor product, with inverse inserting the
identity. Changing the order of blocks and transporting the
characters gives an isomorphic induction by the block
permutation. Thus place the paired block first and add the
other strips in letter order. By the [strip rule](../sommers/degrees.md)
each row gives a horizontal strip, at most one box per
column, each column a vertical strip, at most one per row.
Each step has multiplicity one at every permissible endpoint.
Distributing the direct sums at successive steps counts
the chains. The initial ordered diagrams are $(\sigma,\sigma)$
by I4, giving the common dots. Recording the added boxes gives
exactly C-2.8 on each side. Conversely taking the successive
letter prefixes of a painting recovers all intermediate
diagrams and the two sizes at each divided block. Missing
letters give empty strips. A block divided between two
different letters on opposite sides may be processed in
either relative order there, since the two operations are
independent. The inverse thus recovers each **labeled** tuple
once even when two block sizes coincide.

## U2. The bad coefficient

For $B,M$ the first line of R6 contributes the common diagram
followed by two left rows of lengths $c,d$. The letter sets
after the dots are $(cd,\varnothing)$. The equation
$2t+c+d=n_b$ just totals the boxes. This gives
$[\tau_b:C_b]=P_b$ by U1.

For $C,D$ the target is a specified half on equal diagrams
when $n_b>0$. Frobenius reciprocity for the restriction
in R6 induces that half back to the full ordered diagonal
by I4 and B3. Indeed restriction contains it once and the
other half has the same dimension by odd conjugation.
Thus the induced space has exactly the dimension of the
ordered diagonal. The single trivial permutation block
gives one row on each side, denoted $d$ on the left and
$c$ on the right. The two rows have total size $a$.
This gives $P_b$ with letter sets $(d,c)$ for **either**
choice of half.

For $C^*,D^*$ there are only dots, so $P_b=1$. At positive
rank I4 gives $[\tau_b:C_b]=1$ for type I and zero for
type II. In particular inducing to the full signed group
and then restricting here would insert the opposite half.
At zero each of the preceding three calculations uses a
single empty diagram, one trivial representation and one
empty painting.

## U3. The good coefficient

First work with full ordered labels and ordinary inductions
to $B_{n_g}$. In $D$ remove the final restriction of R7 for
this calculation. In $D^*$ induce $C_g$ up to $B_{n_g}$,
which has the same effect as changing the final target of
every induction in R7 by stages. In each row U1 gives the
following letters after the dots. Counts of letters in this
table refer to both diagrams together.

| Row | Left | Right | Sizes from R7 |
|---|---|---|---|
| $B$ | $c$ | $s,r,d$ | $s,r$ give the two right columns and $a$ is the total number of $c,d$ |
| $C$ | $r,c,d$ | $s$ | $a$ is the total number of $r,s$ and $c,d$ give the left rows |
| $M$ | $s,c$ | $r,d$ | $a$ counts $s,r$ and $a'$ counts $c,d$ |
| $C^*$ | none | $s,r$ | $s,r$ give the right columns |
| $D$ | $s,r,c,d$ | none | $\pi$ gives each of the two left columns and $1$ each of the two left rows |
| $D^*$ | $s$ | $r$ | $a$ counts $s,r$ |

For example the two compact factors in $D$ contribute
permutation signs and hence columns on the left. In
$B,C^*$ the compact factors have signed determinants,
giving columns on the right. In the other three rows
the character on the permutation subgroup
$\mathfrak S_a$ is the ordinary sign and distributes a
column between the sides. These observations and the
ordinary trivial blocks exhaust the factors of R7.

In $B$ the two residuals in R7 determine respectively the
positive and negative label bits. Their sum is one.
In $B,D,C^*$ there are $2t$ dots and each $r$ contributes
two to the positive index, each $s$ two to the negative
index, each $c,d$ one to each. Thus the corresponding R7
conditions are exactly (2.17), using the doubled quaternionic
indices in $C^*$. In the other three rows only total size
is required. This proves that the coefficient of the chosen
ordered endpoint in these full modules is $P_g(S)$.

We now return to the actual good label. In $B,C,C^*$ this
requires no change. For $D$ of positive rank induce the
label up from $D_{n_g}$ in the reciprocity test. By I6 this
asks for both orders. In every possible chain the right
diagram consists of dots and must be contained in the left.
By I3 the left first column in the prescribed order is
strictly longer than the right. Thus the reverse order
contributes zero. In $D^*$ the restriction of the ordered
label is irreducible by the same inequality. Testing this
restriction against $C_g$ is exactly the full test against
its induction used above. This also shows that the good
label of either orthogonal row is unchanged by any odd
conjugation, because it extends to the full group.

In $M$ one must first restrict the module to $D_{n_g}$.
When there is a primitive pair, I6 asks for both orders
and these correspond to $S$ and its complement. Thus the
coefficient of the quotient label is $P_g(S)+P_g(S^c)$.
When there is no such pair the selected half induces to
the single ordered diagonal and gives $P_g(\varnothing)$.
Consequently the sum over quotient labels is exactly $P_g$
in each case. In all rows at zero rank the R7 term is
trivial and there is just the empty painting at the given
form, including the required choice of zero line in $B$.

## U4. The product and the two translates

By T2 the integral group is $W_b\times W'_g$. In all
rows other than $C^*,D^*$, restrict the identity of T5
to this group. The multiplicity of a tensor product of
simples in an external tensor product is the product of
its two multiplicities, by decomposing the two factors
over the complex numbers. U2 and U3 give $P_b P_g$ after
summing all distinct labels. This includes the metaplectic
quotient. An extra extension of $U$ inside $W_\Lambda$
in the real orthogonal or symplectic calculation supplies
no further terms, since T5 already identifies the entire
restriction to $U$.

For $C^*,D^*$ the integral group is $U$ itself. If the
index is two, decompose the induced module of T5 into
its two coset spaces on restriction. The subgroup is
normal by its index. Thus the two spaces are the original
tensor product and its conjugate by a representative
outside $U$. For $C^*$ choose one sign inversion on the
bad block, and for $D^*$ one on each block. These choices
are possible respectively for $n_b>0$ and $n_b n_g>0$,
precisely the two index cases by T2. On the good label
conjugation does nothing in $C^*$ and preserves its
isomorphism class in $D^*$ by U3. On the bad label it
interchanges the two halves, exactly one of which occurs
once by U2. Thus the sum is again $P_b P_g$, independent
of any auxiliary orientation. This calculation requires
the direct even induction of the bad module.

For index one and $n_b=0$ the result follows from U3
alone. The only remaining case is $D^*$ with $n_b>0$ and
$n_g=0$. Here the index is one and only type I contributes
by U2. We check that this is the relevance test for the
**specified** orbit. In a compatible half-frame, use the
positive even bad row sizes $k_i$ with each pair counted
once. The shifted list from its plane has strings
$\rho_{k_i}$ by [P11](../parabolic/ideals.md#p11-which-central-extension).
There are $n_b/2$ negative coordinates and no zero.
The central polynomial detecting the component is their
product. The other component changes its sign while the
absolute values agree. Hence (8.4) selects the compatible
component just for type I. By T1 and C-2.19 only this
component contains a stable maximal null plane. Therefore
the non-relevant branch has coefficient zero. This proves
C-8.6 in full.

## U5. Counting the packet

Use [N7–N8](../casian/counts.md) with the primed pair
space, the prescribed analytic lattice, and the actual
half-neutral point. In particular the genuine projection
commutes with the tensors, and the classical specialization
has already imposed multiplicity one for the retained wall
lines. The maximal-ideal packet has size the sum of the
coherent multiplicities in (7.2). By I5 the support is
exactly the distinct labels used in U4, with no stabilizer
weight left. Therefore U4 proves
$$
 \#\operatorname{Unip}_{\check{\mathcal O}}(G)
     = P_b\sum_{S\subseteq\operatorname{PP}_\star(\check{\mathcal O}_g)}
                       P_g(S)                                  \tag{31}
$$
under (6.17) and (6.18), except for the non-relevant
$D^*$ case where the count is zero. This is C-8.7.
When the dimension test fails there is no eligible
orientation by C-2.19 and T3 gives the empty packet even
before a residual real form is chosen. Thus the zero
conclusion applies in all non-relevant cases.

In particular, at a relevant form the good packet size
is exactly $P_g$ by taking the bad factor empty. The
entirely bad count is $P_b$ with the appropriate relevant
orientation. To apply this also to the bad **group** of
(6.19), recall that for $C,C^*$ this group is of type
$D,D^*$ respectively and the bad diagrams are the same
even-row diagrams. U2 gives identical letter sets in the
two readings. The good residual of size zero contributes
one, in type $B$ with the sign of the designated line.
All these conclusions count simple admissible pairs with
their full compact actions.

## U6. Quaternionic selections

For $C^*$ the left diagram is dotted, so every left
height is at most the corresponding right height. For
$D^*$ the only other allowed left letter is $s$, at most
once per row. Thus the left height at $i+1$ is at most
the dot height at $i$, hence at most the right height
there. By I3 in either comparison the two heights on a
full unselected pair of rows $2X+1,2Y+1$ are $Y+1,X$,
and on a selected pair they are $X+1,Y$. Therefore neither
a balanced positive pair nor a selected pair permits a
painting. Vacant and tailed pairs are neither balanced
nor selected. This proves C-10.1 and hence $P_g=P_g(\varnothing)$
also when the special count vanishes.

## U7. Columns, even rows and the terminal pair

For a column of height $n$ write $z,t,u,v$ for the
cumulative heights through $\bullet,s,r,c$. The exact
tests for a painting are
$$
\begin{gathered}
 0\le z\le t\le u\le v\le n,\qquad v-u,\ n-v\le1,\\
 t_{\rm next}\le z,\qquad u_{\rm next}\le t,\qquad
 v_{\rm next}\le v .
\end{gathered}
$$
Apply them on each side, with forbidden increments zero
and common $z$. Indeed in every row a box through $s$
has only dots strictly to its left, and a box through $r$
only letters through $s$ there, by the order and the two
uniqueness tests. These adjacent inequalities imply weak
decrease of every prefix height and preclude equal $s$ or
equal $r$ anywhere twice in one row. The last two increments
express exactly column uniqueness for $c,d$. Filling the
intervals gives the inverse. Pad by zero columns.

Here and below we use the [column exchanges](../../src/chapters/selection.tex#L93)
to compare the counts, so the proof does not need to
iterate a recurrence at a selected first pair.
For $M$, exchange the columns of the two diagrams at
each chosen pair index of I3, interchanging $s,r$ and
$c,d$ as alphabet names on those columns. The dot heights
are fixed. The middle cumulative heights on both sides
lie between the same dot height and the preceding dot
height, with no upper constraint from a preceding column
at the first index. The last increments are at most one.
Together with the prescribed decreasing final heights of
I3 these are exactly the tests above for the alphabets
$(sc,rd)$ after the dots. The map is an involution between
the two shape choices, preserving total size.

In $B$ let $p_i,q_i$ be the left and right heights. Write
$z_i$ for the common dot height and $t_i,u_i$ for the right
heights through $s,r$. The remaining tests are
$$
 0\le p_i-z_i,\ q_i-u_i\le1,\qquad
 t_{i+1}\le z_i,u_{i+1}\le t_i,\qquad t_1\le u_1 ,
$$
where each middle variable lies in the specified interval
and both differences are between zero and one. All heights
are nonnegative. At the chosen indices interchange $p_i,q_{i+1}$
and also $z_i,u_{i+1}$, fixing the $t$'s and $u_1$.
These are disjoint interchanges of quantities with identical
constraints. They give exactly the shape change of I3 and
preserve $\sum_i(z_i+u_i-2t_i)=\#r-\#s$ on the right.
This proves signature preservation for each label separately,
since total size and the label bit are unchanged. In both
even-row arguments a pair ending in zero works by the
same tests with an empty column. Nothing is chosen from
an infinite zero tail.

## U8. The two inner columns of an odd-row exchange

Take integers $X>Y\ge0$. A column pair with left height
$p$ and right height $q$ in the $C$ alphabet has left
heights $a,b,c$ through dots, $r,c$, and dot height $a$
on the right. In the following pair call the corresponding
heights $a_2,d,e$ and the sizes $p_2,q_2$. Suppose
$p_2\le Y+1,\ q_2\le Y$. With everything in the following
pair except $d$ fixed, the tests involving these variables are
$$
\begin{gathered}
 \max(q_2,d)\le a\le\min(q,b),\qquad b\le c\le p,\quad
                  c-b,\ p-c\le1,\quad c\ge e,\\
                  a_2\le d\le e,\quad e-d\le1 .
\end{gathered}
$$
There is no test on $d$ from the next pair to its right,
since it is the dots $a_2$ that bound the next height
through $r$. We give a bijection from $(p,q)=(Y+1,X)$
to $(X+1,Y)$ preserving $q+b+d-2a$.

If $a\le Y$, keep $a,d$ and add $X-Y$ to $b,c$.
This preserves the two last increments, leaves the
bounds on $a,d$ valid and increases $c$. Otherwise
$a=b=c=Y+1$. Use
$$
(a',b',c',d')=
 \begin{cases}
 (Y,X,X,Y)   & d=Y+1,\\
 (Y,X-1,X,d) & d\le Y .
 \end{cases}
$$
In the first case $e=Y+1$ and $a_2\le q_2\le Y$, so
reducing $d$ is allowed. In both cases $e\le Y+1\le X$,
$X-1\ge Y$ and the new last increments have the required
bounds. Direct substitution gives the claimed invariant
in all three branches.

Conversely $b'\ge X-1$, $c'\ge X$. Subtracting $X-Y$
from $b',c'$ can fail only at $b'-X+Y<a'$ or
$c'-X+Y<e$. The first means $b'=X-1,\ a'=Y$,
forcing $c'=X$, the second exceptional image above.
The other failure requires $c'=X,\ e=Y+1$, hence
$d'=a'=Y$ and, if the first failure was absent, $b'=X$.
This is exactly the first exceptional image. In either
case restore $a=b=c=Y+1$, and restore $d=Y+1$ just
in the first image. All displayed inequalities follow
from $X\ge Y+1$ and the given bounds on the next pair.
This proves mutual inversion including $Y=0$.

## U9. Inserting the preceding column

Write $p_i$ for the left column heights. In $D$ put
$q_i$ equal to the right height in column $i$ and use
$t_i,u_i,v_i$ on the left as in U7 with $z_i=q_i$.
In $C$ put $q_i$ equal to the right height in column
$i+1$, take $t_i$ to be the actual common dot height
and use $u_i,v_i$ through $r,c$ on the left. In both
descriptions the full tests are
$$
 q_i\le t_i\le u_i\le v_i\le p_i,\qquad
 v_i-u_i,\ p_i-v_i\le1,\qquad
 t_{i+1}\le q_i,\quad u_{i+1}\le t_i,\quad v_{i+1}\le v_i .
$$
In $C$ add $t_1\le c_1(R)$. Indeed the one right strip
there requires exactly $q_i\le t_i$ and $t_i$ bounded
by the actual right height. In $D$ the right diagram
consists entirely of dots. This proves the equivalence
by U7.

Except for the initial pair of $C$, the exchange of I3
takes $(q_i,p_{i+1})=(X,Y+1)$ to $(Y,X+1)$.
The preceding bound on $t_i$ is at least $X$, also at
the initial $C$ boundary just described. Moreover
$n=p_i\ge X+1$, $p_{i+2}\le Y+1$, $q_{i+1}\le Y$.
These follow by keeping the two half-row increments of
each neighboring pair between its own extremes. They
include the unpaired ends by I3. Put
$$
(t,u,v)=(t_i,u_i,v_i),\quad
(a,b,c)=(t_{i+1},u_{i+1},v_{i+1}),\quad
(a_2,d,e)=(t_{i+2},u_{i+2},v_{i+2}).
$$
The inner constraints are precisely U8 with $q=q_i$,
$p=p_{i+1},q_2=q_{i+1},p_2=p_{i+2}$. In addition we
have $q\le t$ and the two couplings $b\le t,\ c\le v$.
In the unselected case $X\le t$ already implies both
couplings because $Y+1\le X$. Apply U8 to the inner
letters, leaving the outer ones fixed. The result is
selected data with $X\le t$ and the two couplings
temporarily omitted.

Here is the bijection **from valid selected data to these
temporary data**. If $t\ge X$, make no change. Otherwise
$X-1\le b\le t<X$, so $b=t=X-1$ and $c=X$.
Set $t$ to $X$. If $u\ge X$, set $b=c=X+1$.
If $u<X$, we have $u=X-1$ and $v=X$ from
$c\le v\le u+1$. Set $u=b=X,\ c=X+1$.
In both cases the inner tests hold, since $a\le Y$
and $e\le Y+1$. The outer increments are allowed and
$v$ stays fixed. Every changed outer comparison with a
previous column has a bound at least $X$ as observed
above, including the previous $t$ when present. Thus
all other comparisons survive. In the temporary data
the first change is detected by $b>t$, forcing
$b=c=X+1,\ t=X$. Failing that, $c>v$ forces
$c=X+1,\ v=u=t=b=X$. Restore $b=t=X-1,\ c=X$ in
either case, and restore $u=X-1$ only in the second.
The bounds $a\le Y,\ e\le Y+1$ again give the inner
tests, $t\ge Y$ and both couplings now hold, and the
rest are unchanged or relaxed. With neither failure the
identity applies. This verifies the two-sided correction.

The change preserves $u-2t+q+b+d-2a$ by addition of
the displayed increments. U8 preserves it as well.
In $D$ this is the whole varying part of
$\sum_j(q_j+u_j-2t_j)=\#r-\#s$, so the composition with
the inverse correction preserves the signature. In $C$
the size already fixes the signature, and its initial pair
uses U8 alone with the actual right heights. This proves
the exchange at every position. The proof permits a zero
following column or a tailed next pair. In particular
it does not assume the printed special-shape tail test
for a nonempty selection.

## U10. The good-parity formula

Change the chosen pairs in increasing index order,
recomputing the neighbors in U9 at each step. The shape
bounds used there hold for every intermediate selection.
Reversing the order and using each inverse gives the
inverse map on the fixed form. Thus by U7–U9 the counts
in $B,C,D,M$ are equal at every selection, including
the empty one. This proves C-10.2. There are exactly
$2^{|\operatorname{PP}_\star|}$ selections by the independent
two choices at each primitive pair, even in $M$ by the
ordered calculation of U3. In $C^*,D^*$ use U6 instead.
At good parity the empty bad block has coefficient one,
so (31) now gives C-2.27 with the stated factor in
the four rows and factor one in the two quaternionic
rows. When the primitive set is empty there is exactly
one summand in all six rows. The argument used only
the coherent count and the indicated finite bijections.
