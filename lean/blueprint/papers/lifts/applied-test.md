# Applying the radius reduction to the weighted test

[Weighted supremum](compact-test.md) · [Finite image](fixed-image.md) ·
[Dyadic alternative](dyadic-test.md) · [Projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809)

Use the given irreducible unitary action, nonzero complex linear contraction,
height at least one and nonnegative exponent. Write $p$ for the weighted
supremum. Its triangle inequality and the Hilbert upper bound give
$|p(v)-p(w)|\le\|v-w\|$, hence continuity. Complex homogeneity applied
to a positive real scalar gives positive real homogeneity. Separation
and nonnegativity have already been proved on the full Hilbert space.

Take a real linear isometry $j:W\to V$ from the smooth vector space
with the induced norm. On $W$ the function $p\circ j$ has the same
positive homogeneity by linearity. It is nonnegative and separates
vectors by injectivity. For every radius assume there is an approximation
as in the finite-image comparison, using this $p$ and $j$. Apply the
finite-image estimate to obtain its fixed-radius conclusion for
$p\circ j$. When $L$ is nonnegative and positively homogeneous,
apply the dyadic alternative with these exact data. Its least costs,
normalized witnesses and comparison for all vectors use the same
weighted test, evaluated after $j$. If $L$ vanishes identically a
single approximation at radius one suffices, giving exponent zero.

The approximation at each radius remains to be constructed from
the full compact action. These implications are conditional on that
input and the given unitary realization.

The [simultaneous estimates](simultaneous.md) reduce the common
finite image to a joint approximation and evaluations of compact intertwiners.
