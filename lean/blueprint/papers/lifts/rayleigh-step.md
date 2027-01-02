# One symmetric perturbation for the compact projection test

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Dyadic alternative](common-column-image.md) ·
[Real homogeneity](../../../CombUnipotent/Unitary/UFAppliedReal.lean)

## S1a. The finite comparison

Work on a real inner product space $V$, possibly incomplete. In the
application take the underlying real space of the smooth vectors.
Fix a symmetric real linear map $D$ and a real constant $C\ge0$
such that $\|Dx\|\le C\|x\|$. For $t>0$ with $tC\le1/2$ put
$$
                  u=v+tDv,\qquad z=\|u\|^{-1}u .
$$
Such a step is available, for instance $1/(2(C+1))$. If $\|v\|=1$,
then $\|tDv\|\le1/2$ by the bound. The triangle inequality in both
directions gives $1/2\le\|u\|\le3/2$. Thus $z$ is well defined and
unit, $\|u\|^{-1}\le 2$ and $u=\|u\|z$.

By symmetry and real bilinearity,
$$
 \langle Du,u\rangle=\langle Dv,v\rangle
       +2t\|Dv\|^2+t^2\langle D(Dv),Dv\rangle.
$$
Indeed the two cross terms are the same since
$\langle D(Dv),v\rangle=\langle Dv,Dv\rangle$. Cauchy–Schwarz and
the bound on $D$ give $\langle Dx,x\rangle\ge-C\|x\|^2$ for every
$x$. The last term in the expansion is consequently bounded below
by $-t^2C\|Dv\|^2$, which is at least $-t\|Dv\|^2$.
Suppose for $\varepsilon\ge0$ we know
$$
            -\varepsilon\le\langle Dv,v\rangle,\qquad
                          \langle Dz,z\rangle\le\varepsilon .
$$
The second inequality implies
$\langle Du,u\rangle\le\|u\|^2\varepsilon\le3\varepsilon$.
Comparison proves
$$
                  t\|Dv\|^2\le4\varepsilon.                 \tag{S1a}
$$
The bound applies to the original unit $v$.

## S1b. The old errors after perturbation

Let $b$ be nonnegative, subadditive and positively homogeneous
for strictly positive real scalars. Suppose $b(Dv)\le Kb(v)$.
Subadditivity gives $b(u)\le(1+tK)b(v)$ and then
$$
                       b(z)\le2(1+tK)b(v).
$$
For another real linear map $A$ one has
$$
           Au=Av+tD(Av)+t(ADv-DAv).
$$
Consequently if $\|ADv-DAv\|\le e$, then
$$
   \|Au\|\le (1+tC)\|Av\|+te,\qquad
   \|Az\|\le 2((1+tC)\|Av\|+te).
$$
These follow by the triangle inequality, the bound on $D$ and
the same normalization. No continuity of $b$ in the original
norm is used.

For the application take $D=T-\beta I$ and $A=S-\lambda I$,
where $T,S$ are the new and an old operator. The commutator is
unchanged since scalar maps commute with each linear map.
Symmetry is preserved by the real shift. If $\|Tx\|\le M\|x\|$
then $\|Dx\|\le(M+|\beta|)\|x\|$. If $b$ is a seminorm with
$b(Tx)\le B b(x)$, subadditivity and absolute homogeneity give
$b(Dx)\le(B+|\beta|)b(x)$. For a unit vector the shifted
expectation is $\langle Tv,v\rangle-\beta$.

These estimates are local to one step. Selecting a limiting
expectation, proving attainability for a whole finite list,
identifying the differentiated operators and excluding the
exceptional sequence are further steps toward the polynomial
bound. The existence of the given unitary action in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
is an input to that application.

[Threshold selection](rayleigh-threshold.md) applies this comparison to extend an attainable list under stability of the previous errors.
