# The entirely bad induction

[Counting v4, Proposition 9.3](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=61) · [C07](../../../../papers/BMSZ_JEMS_correction.tex#L389) · [#780](https://github.com/jiajunma/unipotentrepn/issues/780) · [The compact operators](../ac/fine-types.md) · [The linear input](linear.md)

## B1. The flag and every constituent

Use the bad group $G_b$ of (6.19), the chosen relevant
orbit on it, and its parabolic $P_b$. In the two symplectic
rows $C,C^*$ this is the split or quaternionic **even
orthogonal** group on the bad part. Write $h_i$ for the
row lengths of $\check{\mathcal O}'_b$ in decreasing order.
By J3–J5 every linear input is induction from these
blocks with precisely the signs specified by its painting.
In quaternionic type the actual sizes are $h_i/2$.
The real linear inputs on the metaplectic Levi have the
extra single sheet of J5. Refining the maximal null plane
by this linear flag and using N2 identifies the normalized
induction $Y$ with induction from the corresponding scalar
characters in the same order. The orthogonal residual is
zero or the single negative line, with trivial special group.
The metaplectic residual on the zero space has its prescribed
genuine character. In the Levi multiplication the two deck
signs agree, so the joint product descends through the
diagonal kernel. In compact coordinates the root on the
product is the product of the roots. Thus the quotient
acts by the prescribed single genuine sign.

J1 places the strings $\rho_{h_i}$ on the marked half.
They are exactly the half-neutral coordinates of the
paired diagram. Indeed a pair of equal rows has its two
strings opposite in the self-dual space, and the string
on a single member is stable as a multiset under negation.
In positive very even rank the product of these coordinates
in a half-frame of the actual plane selects the correct
full central value by P11–P12 and relevance of that plane.
Any determinant change on identifying this frame with
the marked frame acts on the parameter by the corresponding
sign change, exactly as on that polynomial. In the other
cases there is no additional component choice. At rank zero
use the empty list and the stipulated kernel action.

The normalized flag module is admissible and has finite
length by N6. By [the mixed calculation](../parabolic/ideals.md#p12-the-application-of-the-ideal-formula)
with the good part empty, the symbol of every subquotient
lies in the connected closure for this central character.
By J2 every simple factor of $Y$ belongs to the required
primed packet. At this stage no length-one conclusion
follows from the individual top coefficients. There can
be more than one top orbit.

## B2. A distinguished factor

Test all exterior powers of the first orthogonal factor
of size $n_b$ in the split orthogonal cases, including
the odd group. In $M$ test all exterior powers of the
dual of the defining unitary space, multiplied by the
half determinant restricting to the character chosen in
(2.15). In the quaternionic orthogonal case test just
the trivial type. Count compact homomorphisms from
these tests and add the dimensions.

By FT1 the sum is one for the split orthogonal cases.
In $M$ the compact block projection is to the orthogonal
subgroups on the blocks. After canceling the half determinant
each dual block restricts to the self-dual defining
orthogonal representation. Hence the independent signs
force the basis covector wedge of exactly the marked
coordinates, in just the sum of their sizes as degree.
The full block group acts on that line by the required
product of determinants. This proves the same assertion
for the dual convention. In quaternionic orthogonal
type the inducing character is trivial. The constant
function spans the only compact invariant line by
compact transitivity. For the empty flag take just
the zeroth power or trivial type with the indicated
kernel action. Exactness of compact projection in
finite-length sequences gives just one simple factor
$F(Y)$ of total test multiplicity one, occurring once.

We check separation on that factor. The operator proof
FT2–FT4 applies verbatim in the orthogonal cases. For
$M$ replace the polynomial $(QR)^m$ of FT2 on $E$
by $(RQ)^m$ on $E^\vee$, where $Q:E^\vee\to E$ and
$R:E\to E^\vee$. It transforms by conjugation on
$E^\vee$. On the split torus it has the same diagonal
$\nu_i^{2m}$, so the derivation on the exterior slots
gives the same leading sum on the covector wedge. The
twisting line carries the identity. The minimal-series
embedding uses exactly the repeated sign strings with
exponents $-\rho_{h_i}$, since all linear half moduli
are unchanged and the common cover character cancels
in the adjacent intertwiner. The FT3 computation is an
isomorphism of the generic pair modules, so it preserves
the operator scalar on the dual test too. Polynomial
extension and the degree induction of FT4 now recover
the same marked power sums. Exactness and naturality
on the line in FT2 allow all these scalars to be read
on $F(Y)$.

Consequently isomorphic distinguished factors give the
same marked multiplicities at every height, hence the
same linear painting by A3 and the same input by C-2.12
and J5. The quaternionic row has only one input, so
separation holds there as well. This proves injectivity
before any assumption of simplicity of $Y$.

## B3. Exhaustion and length

By C-9.2 the number of inputs equals the corrected
bad painting count. By C-8.7 applied to the actual
relevant entirely bad group this equals the number
of simple classes in its primed packet. In the split
even case either chosen orientation gives that count.
In quaternionic orthogonal type the relevant component
is the type I component of U4. Thus the injection
$\pi'\mapsto F(Y(\pi'))$ is onto. Every simple factor
of every $Y$ belongs to this packet by B1, so every
such factor has total test multiplicity one. Additivity
gives
$$
       \operatorname{length}(Y)
        =\sum_T\dim\operatorname{Hom}_{K_0}(T,Y)=1 .
$$
This also proves nonvanishing. Hence $Y=F(Y)$ up to
isomorphism, and the normalized induction of (9.3)
itself is the required bijection. No uniqueness of a
real orbit over the complex orbit enters the proof.
