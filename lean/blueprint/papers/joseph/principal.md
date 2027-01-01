# The preorder and its quotient on the regular module

[Counting v4, Definition 3.20](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Occurrence](support.md) · [Signed labels](labels.md) ·
[Principal spans](https://github.com/jiajunma/unipotentrepn/issues/863)

Let $d$ be any complex basis of the functions on a finite group
$W$, indexed by $W$. Let $U_i$ be the principal span from the
[regular support calculation](support.md) and $D(i)$ the double cell
at $i$. Use the convention that a path from $i$ to $j$ means that
the coefficient of the new vertex is read in the translate of the
preceding basis vector. Paths for the product action are equivalent
to mixed paths for the two regular factors.

## Comparison of principal spans

One has $U_j\subseteq U_i$ exactly when there is a path from $i$ to
$j$. A path from $j$ to any $k$ can be appended to a path from
$i$ to $j$, so the inclusion follows by the basis coordinate
criterion for the two spans. Conversely $d_j\in U_j$ and its
$j$-coordinate is one. Thus $d_j\in U_i$ forces a path from $i$ to
$j$. In particular $U_j=U_i$ holds exactly for $j\in D(i)$.

For a finite-dimensional complex test $X$ let $P_X$ be the sum of
the $U_i$ for which the right multiplicity $m_i(X)$ is nonzero.
This definition is independent of any choice and gives the zero
subspace when the index set is empty. If $X$ is irreducible it
occurs, and the indices with $m_i(X)\ne0$ form one double cell.
Thus for each occurrence $i$ one has $P_X=U_i$, since all summands
are the same and there is at least one.

For irreducible $X,Y$ the occurrence relation of
[H11](constituents.md) is therefore equivalent to
$P_Y\subseteq P_X$. In the forward direction take the two witnesses
of the relation and apply the path criterion. In the other direction
choose any occurrence of each test and apply the criterion backwards.
This proves both reflexivity and transitivity. Mutual comparability
in the two directions means equality of the spans. It is equivalent
to a common occurrence, since the two chosen indices then have equal
principal spans and hence are in the same double cell. It is also
equivalent to equality of the two occurrence sets, each of which is
nonempty. This argument applies to a single vertex.

## All classes in a resolution

Take a resolution $S$ of the regular character, with label set $L$
and simple representations $X_l$. Every index $i$ supports at least
one label. Indeed its component contains $i$ by reflexivity, so
the space of complex functions on the component is nonzero. Its
character at the identity is its positive dimension. In the
[character expansion](../../../CombUnipotent/JInduction/Central.lean)
the coefficient of the label $l$ is exactly $m_i(X_l)$. If every
coefficient vanished the character at the identity would vanish.

The map $l\mapsto P_{X_l}$ takes values in the range of $i\mapsto
U_i$ by existence of an occurrence, and is onto this range by the
preceding paragraph. Its kernel relation is mutual comparison by
the first part. Factoring out the kernel gives a bijection of the
classes with the set of actual principal spans. Order the latter by
reverse inclusion. The bijection reads the original preorder on
representatives, so this order on classes is well defined and
antisymmetric. The fibre over $U_i$ consists exactly of the labels
of the whole component at $i$.

On the signed basis of an integral Coxeter system, identify the
labels across two systems as in the [signed comparison](labels.md).
Applying the two comparisons with reverse inclusion to the signed
order theorem shows that inclusion of principal spans is reversed
by this label bijection. Equality of spans is preserved in both
directions. Every transported label class is therefore the full
class of the transported label, using surjectivity for the converse
inclusion. This does not require a special label.

The span calculation realizes Definition 3.20 on the regular module.
To apply it to the coherent families in the paper one must also
compare the ambient induced basis and the actual action of
coherent continuation.
