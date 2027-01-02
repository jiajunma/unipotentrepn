# The central tests before evaluating the shifted trace

[Input of (2.2)](theorem21-input.md) ·
[Central projection and root table](../ac/trace.md) ·
[#381](https://github.com/jiajunma/unipotentrepn/issues/381) ·
[#382](https://github.com/jiajunma/unipotentrepn/issues/382) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707)

We use the complex general linear, symplectic and full
orthogonal matrix groups. The parameter is $\lambda$,
the weight on the highest line is $\lambda-\rho$.
The test on the fixed center can be checked before
any alternant or division at a singular parameter.

## I180. Restriction detects the highest symbol

Take $z$ in the center of $U(\mathfrak g)$, of PBW
order $j$, with nonzero symbol $p$ of degree $j$.
The polynomial $\lambda\mapsto\chi_\lambda(z)$ has
degree at most $j$ by [Z1](../ac/trace.md). Its degree
$j$ part is the restriction of $p$ to the Cartan dual,
extended there by zero on the root spaces. Indeed
order the negative roots first, Cartan next and
positive roots last. Interchanging letters changes
only lower degrees. The contribution on the highest
line comes from words in the Cartan alone, and the
shift by $-\rho$ leaves their highest parts unchanged.

This restriction is nonzero. Use the trace form to
write $p$ on the Lie algebra. It is invariant under
the connected matrix group by centrality, acting on
the finite PBW step. Take $h_0$ diagonal with every
root nonzero on it, possible by avoiding finitely
many proper hyperplanes. Let $b$ range over the sum
of root spaces and $u$ over the Cartan. With
$k(b)=(1+b/2)(1-b/2)^{-1}$ the map
$$
           (b,u)\longmapsto k(b)(h_0+u)k(b)^{-1}
$$
has linear part $u+[b,h_0]$ at $(0,0)$. This is
invertible by [Z2](../ac/trace.md). The Cayley matrices
are in the identity component near zero, by scaling
$b$ to zero. In type A take the open where both
factors are invertible.

If $p$ vanished on the Cartan, the substituted
rational function would be zero. To test this, clear
denominators nonzero at the origin. The lowest nonzero
homogeneous part of $p(h_0+Y)$ then contributes that
same part applied to $u+[b,h_0]$, times a nonzero
constant. All terms from a nonlinear substitution
in that part have greater degree. The displayed
linear map is invertible, so cancellation is impossible.
Equivalently substitute $(sb,su)$ and compare the first
nonzero power of $s$ in the cleared polynomial.
There is no need for an inverse of the full chart.
This proves injectivity of the central polynomial map.
With no roots the restriction is already the identity
on symbols, also for the scalar algebra.

## I181. Generators and separation on the fixed center

Use the ordinary defining trace to identify the dual
of each matrix Lie algebra here. A diagonal covector
with coordinates $u_i$ corresponds to entries $u_i$
in the linear case and opposite pairs $\pm u_i/2$
in the skew cases, with the middle zero when present.
For $k\ge1$ symmetrize the polynomials
$$
        \operatorname{tr}(X^k)\quad\text{or}\quad
        2^{2k-1}\operatorname{tr}(X^{2k})
$$
respectively. Thus $X$ here represents the covector.
The resulting words are fixed under the full group by
invariance of the polynomials and equivariance of the
average of all orders. They are central by differentiation.
By I180 their evaluation polynomials have highest terms
$\sum_i u_i^k$ or $\sum_i (u_i^2)^k$, respectively.
For the half-trace identification in type $M$ the pairs
are instead $\pm u_i$ and the multiplier in front of
the even trace is $1/2$. Thus the same leading power
sums apply with the actual Cartan parameter. Take
$1\le k\le r$, where $r$ is the number of coordinates.

Apply [I38](packet-growth.md) to the evaluation.
The singular vector for each simple reflection and
polynomial interpolation prove Weyl invariance for
every parameter. The middle interchange preserving the
positive roots supplies the last sign on full fixed
words. Thus an evaluation on the fixed center is symmetric
in the $u_i$ in the linear case or in $u_i^2$ otherwise.
Indeed changing each sign separately eliminates all
odd exponents. For either list of variables $x_i$ put
$e_j$ equal to the elementary symmetric polynomials
and $p_j=\sum_i x_i^j$. The coefficient of $t^{j-1}$
in the derivative of $\prod_i(1+x_i t)$ gives
$$
             j e_j=\sum_{l=1}^j (-1)^{l-1} e_{j-l}p_l,
             \qquad e_0=1 ,
$$
by multiplying that product by the sum of
$x_i/(1+x_i t)$ and using just the first $j$ terms.
A symmetric homogeneous polynomial has decreasing
exponent tuple $\nu$ on its lexicographically largest
monomial. The product $\prod_j e_j^{\nu_j-\nu_{j+1}}$
with $\nu_{r+1}=0$ has the same leading monomial with
coefficient one. Subtract its required multiple and
repeat through the finite list in that degree. This
expresses the polynomial in the first $r$ power sums
with the prescribed homogeneous weights.

Evaluation on the highest line is multiplicative.
Substitute the actual central words in this expression
for the top degree, subtract and descend in degree.
Lower terms are invariant by I38, so the process
continues to constants. This proves surjectivity
onto the stated polynomial ring and, by I180, generation
of the fixed center by those words. The empty list gives
just the scalars. The character on the fixed center
determines and is determined by the unordered $x_i$,
since the elementary functions give the coefficients
of $\prod_i(T-x_i)$ with all multiplicities. The
two possible exact signs in type $D$ with no zero
coordinate are identified here only on that center.
A zero coordinate allows a spare sign reversal inside
the even signed permutations. For products perform
the same reductions in each list of variables.
This is the part of [Z4](../ac/trace.md) needed for
testing central values. The Laurent order calculation
still needs the separate trace identity of Z3.
