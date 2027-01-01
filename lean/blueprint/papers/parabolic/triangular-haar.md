# Triangular translations and the Levi-first measure

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Ambient and Levi measures](polar-haar.md)

## The step in the radical integral

Use the positive distances from the diagonal in a real block model of
the radical. The required multiplication rule for the next layer has
the following form, with the preceding coordinates in $X$ and the new
coordinate in an additive group $E$:
$$
 (a,u)(x,y)=(B(a,x),u+P(a,x)+y).
$$
In the paper $u,y$ are in a real vector space and $P$ is a polynomial
in the lower layers. Only measurability, associativity of addition and
commutativity of this single layer are needed in the measure step.
Take s-finite measures $\mu,\nu$ on $X,E$ respectively and suppose
$\nu$ is invariant under additive translations. Fix $a,u$. The left
translate is the skew product of the previous left translation
$x\mapsto B(a,x)$ and the translation $y\mapsto u+P(a,x)+y$.
If the first preserves $\mu$ and the shift is measurable, the product
preserves $\mu\times\nu$. Indeed integration at fixed $x$ removes
the inner translation. Apply invariance of the base to the remaining
integral, using Tonelli for nonnegative tests. This is precisely
the skew product theorem for measures. The right translate has
$x\mapsto B(x,a)$ on the base and shift $P(x,a)+u$ in the fibre,
since $y+P(x,a)+u=(P(x,a)+u)+y$. This gives the same conclusion
on the right with the corresponding base hypothesis. Together with
ordinary translations in the first additive layer these implications
apply successively to any number of layers, including zero-dimensional
ones. The conclusion is for a given triangular law. Constructing that
law from the flag and the Cayley chart is a separate step.

## Translation of the chart measure

Let $L$ be a Levi group with a left and right invariant s-finite
measure $\lambda$. Write $N$ for the finite-dimensional real coordinate
space with additive Haar measure $\nu$, and $Z$ for a measurable
multiplication law on these coordinates with left and right translations
preserving $\nu$. For a fixed $p=\ell_0 n(A)$ in the parabolic group
use a measurable chart $q(\ell,X)=\ell n(X)$ with the indicated two
translation identities. Write $m=q_*(\lambda\times\nu)$.

For the left action the coordinate formula is
$$
  (\ell,X)\longmapsto(\ell_0\ell,Z(d(\ell),X)),\qquad
                 d(\ell)=C_{\ell^{-1}}A.
$$
Assume the shift is measurable. The fibre action preserves $\nu$ at
every $\ell$, and left translation on the Levi preserves $\lambda$.
Apply the skew product theorem and compose with $q$. The left
translation identity for the chart gives $(p\cdot)_*m=m$. If the
identity holds for each $p$ this proves left invariance on the group.

For the right action take the real linear automorphism $C=C_{\ell_0}$.
The coordinate formula is
$$
  (\ell,X)\longmapsto(\ell\ell_0,Z(C^{-1}X,A)).
$$
The inverse linear map has determinant $(\det_{\mathbf R} C)^{-1}$,
which is nonzero. The linear change of variables formula on additive
Haar measure therefore gives $(C^{-1})_*\nu=|\det_{\mathbf R} C|\nu$.
Postcomposition by the right translation $Y\mapsto Z(Y,A)$ preserves
that multiple, since it preserves $\nu$. The Levi component acts by a
measure-preserving right translation. The image of the product under
the two separate maps is the product of their images. The positive
scalar in the second measure pulls out of the product and out of the
final pushforward by $q$. Hence the right translate of $m$ is
$|\det_{\mathbf R} C|m$ and nonnegative tests acquire this same
factor. This fixes the direction of the unnormalized modulus before
any square root. It also covers $N=0$ where the determinant is one.

For a homeomorphic chart with Borel structures, local finiteness
on compact sets and positivity on nonempty open sets pass to $m$,
by compact preimages and nonempty open preimages respectively.
With left invariance this gives a left Haar measure. Identifying the
actual group chart, the identity for each parabolic element, the
radical determinant and the projected section operators is still
required. No splitting or quotient of the covering kernel is used.

The [modular character comparison](modulus-comparison.md) transports the chart factor to any Haar choice and gives the Iwasawa test.
