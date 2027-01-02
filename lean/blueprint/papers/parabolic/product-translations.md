# Two translations in the lifted product chart

[JAMS A-9.5, #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The homeomorphism](levi-homeomorphism.md) ·
[Diagonal conjugation](levi-action.md) · [The power construction](radical-power.md)

## L8. Moving a diagonal lift

Use subgroups $L,P$ of a group $H$, a space $E$ with a product
$Z$, a function $w:E\to H$ with $w(Z(a,b))=w(a)w(b)$ and a
chart $q:L\times E\to P$ with $q(\ell,a)=\ell w(a)$ in $H$.
Assume that for each $\ell\in L$ a real linear automorphism
$A_\ell$ satisfies
$$
                  \ell w(b)\ell^{-1}=w(A_\ell b).
$$
Put $b=A_\ell^{-1}a$ and multiply by $\ell$ on the right.
This gives $w(a)\ell=\ell w(A_\ell^{-1}a)$, including all
components and covering fibres. Consequently
$$
 q(k,a)q(\ell,b)=q(k\ell,Z(A_\ell^{-1}a,b)).
$$
Indeed both sides have value $k\ell w(A_\ell^{-1}a)w(b)$
in the ambient group, after associating the products and moving
$\ell$ past $w(a)$. Equality of the two subgroup values follows.

For a fixed $p\in P$ write $(k,a)=q^{-1}p$. Taking the fixed
point first or second gives
$$
  p q(\ell,b)=q(k\ell,Z(A_\ell^{-1}a,b)),\qquad
  q(\ell,b)p=q(\ell k,Z(A_k^{-1}b,a)).
$$
The inverse automorphism on the right is determined by $p$.
The shift on the left varies with the input.

## L9. Continuity of the variable shift

Suppose $H$ is a topological group, $E$ a topological vector
space, $Z(b,0)=b$ and $q$ a homeomorphism. The shift
$\ell\mapsto A_\ell^{-1}a$ equals
$$
   \ell\longmapsto\operatorname{pr}_2
                \bigl(q^{-1}(p q(\ell,0))\bigr).
$$
Apply the first translation identity at $b=0$, use the right
identity and cancel $q$ to obtain this equality. The expression
on the right is a composite of continuous maps. In particular
the shift is measurable for the Borel structures. The argument
requires no continuity assumption on an arbitrary choice of
coordinate automorphisms.

## L10. The actual skew coordinates

Use the grading, involutions, full preimages, discrete central
kernel of exponent dividing $k>0$, and local lifts of L7. Let
$E=X\times Z$ be the two skew slices and write
$$
 (x,u)*(y,v)=(x+y,u+[x,y]/2+v).
$$
Here the correction lies in the second slice by the stated
bracket closure. Its value at $(x,0)$ is zero by the two zero
products in the bracket. Thus zero is a right identity.
The power construction gives a multiplicative lift of this
law by J99, since membership in each slice supplies its grade.
L7 gives the chart on precisely the given groups.

For $\ell\in L$ the matrix $\rho(\ell)$ is diagonal in this
grading. Apply the diagonal action theorem to that matrix and
the same power construction. It gives a bijective real linear
map, acting by the two conjugations in the two slices and
intertwining the lift with conjugation by $\ell$. Regard this
map as a linear equivalence using its bijectivity. Choose such
a map separately for each $\ell$. Applying L8 and L9 now
gives both translations in one and the same chart, with
continuous left shift. No choice of a group section occurs.

These identities still require the specified matrix and covering
data when applied to an individual real group. The Haar and
determinant comparisons and the weak cycle multiplicities have
their own hypotheses.

[The chart measure and the intrinsic modulus](product-modulus.md) use these two formulas on the skew coordinates.
