# Order reversal on the two regular bases

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H11](lefschetz.md#h11-the-sign-and-the-order) ·
[Signed inversion](inversion.md) ·
[Wall cells](../../../CombUnipotent/Cartans/RealParameterDoubleCell.lean) ·
[The product action](../../../CombUnipotent/Cartans/RealParameterDoubleSpan.lean) ·
[Order reversal](https://github.com/jiajunma/unipotentrepn/issues/856)

Fix a finite Coxeter group $W$ in the universe of the wall calculation.
Write $b$ for its longest element and $e(x)=(-1)^{\ell(x)}$. By length
parity $e(xy)=e(x)e(y)$, $e(x^{-1})=e(x)$ and $e(x)^2=1$. In
particular $e(x)$ never vanishes. These statements follow by reducing
the exponent modulo two and using the Coxeter length identity for a
product modulo two.

## The two bases

Use the actual space $V=\mathbb C^W$ with its bilinear pairing
$[f,g]=\sum_x f(x)g(x)$. Its symmetry and linearity follow term by term.
Let $T_y$ be the canonical column evaluated at one and viewed over
$\mathbb C$. Put $c_y(x)=e(y)e(x)T_{by}(bx)$.
The scalar extension of the integral calculation in (I) gives
$$
             [c_i,T_j]=[i=j]=[T_i,c_j].
$$
Thus each family is independent. For instance, if
$\sum_j a_jT_j=0$, pairing with $c_i$ gives $a_i=0$ for every $i$.
The same argument with the two families interchanged works for $c$.
Each family has as many elements as the dimension of $V$, so both
are bases. For any vector, substitute its expansion in either basis
into the pairing with the other family. The coordinate at $j$ is the
pairing against the other vector with index $j$. The argument uses
the bilinear pairing throughout.

## The two commuting actions

For $p=(a,r)\in W\times W$ set
$$
                (P(p)f)(x)=f(a^{-1}xr).
$$
This defines a representation by complex linear maps. Precomposition
is linear and the identity fixes each vector. For $q=(d,t)$ the action
$P(p)P(q)$ evaluates at $d^{-1}a^{-1}xrt$, as required by $pq$.
In particular the right action on basis vectors sends the index $y$
to $yr^{-1}$, so both factors act on the left as representations.
The substitution $x=azr^{-1}$ is a bijection with inverse
$z=a^{-1}xr$. It proves
$[f,P(p)g]=[P(p^{-1})f,g]$.

Let $A(p;i,j)$ and $D(p;i,j)$ be the coefficients at $j$ of the
translates of basis vector $i$ in the $T$ and $c$ bases, respectively.
Taking coordinates by the preceding pairing gives
$$
              D(p;i,j)=[T_j,P(p)c_i]
                  =[c_i,P(p^{-1})T_j]=A(p^{-1};j,i).
$$
Also let $\theta(p)=(bab,r)$. Then
$$
     D(p;i,j)=e(i)e(j)e(a)e(r)\,A(\theta(p);bi,bj).
$$
Indeed the summand on the left at $x$ is
$T_j(x)e(i)e(a)e(x)e(r)T_{bi}(ba^{-1}xr)$.
On the right substitute $bx$ for the row of the pairing defining
$A$. Since $b^2=1$ and $b^{-1}=b$,
$$
     c_{bj}(bx)=e(j)e(x)T_j(x),\qquad
     (bab)^{-1}(bx)r=ba^{-1}xr .
$$
After multiplying by the indicated four signs, the two copies of
$e(j)$ cancel. This proves the identity at every term of the reindexed
sum, with no positivity or noncancellation assumption on matrix entries.

## From coefficients to the actual double cells

The two identities show that $D(p;i,j)$ is nonzero precisely when
$D(\theta(p)^{-1};bj,bi)$ is nonzero. Hence any edge from $i$ to $j$
for the product action in the $c$ basis gives an edge from $bj$ to
$bi$. Applying the implication twice gives the converse. Reversing
a path preserves its length. More explicitly, the empty path maps
to the empty path and the reversal of a path with a last edge is
that reversed edge followed by the reversal of the shorter path.
Use $b^2=1$ again for the converse.

The theorem on the product action in the wall calculation identifies
this reachability with closure under edges from either factor. Thus
$i$ reaches $j$ for the two-sided relation exactly when $bj$ reaches
$bi$. Apply the equivalence in both directions to identify the double
cell of $bi$ with the left translate by $b$ of the double cell of $i$.
The map on cells is an involution. All steps work for products and
for a group with no simple generators. This proves the order statement
on the regular bases. The comparison with the projective and simple
objects in H10 and the identification of irreducible constituents on
the cell quotients are further requirements for C-3.21 and C-3.38.
