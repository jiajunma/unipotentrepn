# Complementary collections in the regular comparison

[Counting v4, §3.8](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=27) ·
[E8](exceptional.md#e8-the-unique-dual-cell) · [Transport](transport.md) ·
[Descent collections](https://github.com/jiajunma/unipotentrepn/issues/864)

For the simple basis the index set used in C-3.13 is
$$
 A(u)=\{i\in B\mid \ell(u)<\ell(us_i)\}.
$$
We calculate with this set explicitly. The identification with the
negative simple operators on the geometric basis is a further
comparison. Use $e:W\to W'$ and $f:B\to B'$ carrying simple generators
to simple generators and a longest element $b$ as in the transport
calculation. Put $d(u)=e(bu)$.

## At a single index

Length is preserved by $e$. The products
$e(u)s'_{f(i)}$ and $e(us_i)$ agree. Thus $f(i)\in A'(e(u))$ if
and only if $i\in A(u)$. For longest translation compare
$$
\ell(bu)+\ell(u)=\ell(b),\qquad
\ell(bus_i)+\ell(us_i)=\ell(b).
$$
By associativity and cancellation, $i\in A(bu)$ if and only if
$\ell(us_i)<\ell(u)$. Multiplication by a simple generator increases
or decreases length by exactly one. There is no equality case, so
this last inequality is equivalent to $i\notin A(u)$. Combining
the two calculations gives
$$
 f^{-1} A'(d(u))=A(u)^c.
$$
For $Z\subseteq B'$ put $T(Z)=(f^{-1} Z)^c$.
Then $T(A'(d(u)))=A(u)$. The analogous operator for the inverse
bijection is an inverse on both sides by membership at each index.
In particular $T$ is injective on the whole power set.

## On a double cell

For the signed regular basis write $D(o)$ for the double cell
through $o$ and $\mathcal A(o)=\{A(u)\mid u\in D(o)\}$.
The [regular comparison](transport.md) identifies $D'(d(o))$
with the image under $d$ of $D(o)$, so
$$
 Z\in\mathcal A'(d(o))\quad\Longleftrightarrow\quad
 T(Z)\in\mathcal A(o).
$$
For the forward implication take a vertex of the target cell,
lift it along the cell image identity and apply the pointwise
formula. For the converse choose $u\in D(o)$ with $A(u)=T(Z)$.
The same formula gives $T(A'(d(u)))=T(Z)$ and injectivity gives
$A'(d(u))=Z$. This also proves equality of the collections with
the corresponding images under the two complementary maps.
No argument requires a nonempty set of simple indices or
irreducibility of the Coxeter system.

The [bijection of occurring labels](labels.md) at $o,d(o)$ gives
all right types of these same two components. If a source label
occurs at $o$, its signed image occurs at $d(o)$. Every target
vertex at which this image occurs belongs to that same double
cell, by [uniqueness of support](support.md). Thus prescribing any
one transported label specifies the target double cell uniquely.
Uniqueness from the collection alone also needs separation, as
explained in E8.
