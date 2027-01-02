# Right constituents of the double cell quotient

[Counting 3.22(a), L9](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[The two basal spaces](basal-split.md) ·
[Right dual support](right-dual.md) ·
[Task #886](https://github.com/jiajunma/unipotentrepn/issues/886)

## B15. The actual quotient

Write $G$ for the Weyl group and $H$ for the integral subgroup.
Use the given coherent family space $E$ with its right $H$ action,
the principal span $A$ at the chosen label $u$, and the strict
span $A_0$. The principal span is the sum of the span of the cell
and $A_0$, so $A_0\subset A$. The right action preserves $A$
by right reachability and $A_0$ by the absence of a return path.
Regard $A$ as a subrepresentation of $E$ and take the preimage
$N$ of $A_0$ under the inclusion $A\hookrightarrow E$. It is a
subrepresentation and its image in $E$ equals $A_0$. The inclusion
gives containment in one direction. In the other direction any
$x\in A_0$ lies in $A$ and so defines an element of $N$ mapping
to $x$. Use the resulting representation on $A/N$ with
$h[x]=[hx]$. This constructs the right action on the specified
quotient without choosing a complement.

## B16. Lifting along the quotient map

For complex representations of the finite group $H$, consider
a surjective intertwiner $f:B\to C$ and an arbitrary intertwiner
$i:X\to C$. The complex number $|H|$ is nonzero, so by Maschke
every submodule of the $\mathbb C H$ module $B$ has an invariant
complement. On a complement to $\ker f$, the restriction of $f$
is injective and is onto by decomposing any preimage into its
kernel and complement parts. Its inverse followed by inclusion
therefore gives a right inverse of $f$ over $\mathbb C H$.
Compose with $i$. This is precisely the semisimple module lifting
property. Under the correspondence between intertwiners and group
algebra linear maps the underlying functions are unchanged.
The resulting intertwiner $j$ satisfies $f(jx)=i(x)$ for all $x$.

For any subrepresentation $N$ of $A$, the linear quotient map
$A\to A/N$ is surjective since every class has a representative.
It intertwines by the formula for the quotient action. Thus the
lift exists for every $i:X\to A/N$. If $i\ne0$, a vector with
$i(x)\ne0$ also has $j(x)\ne0$. The inclusion into $E$ is
injective and commutes with the action by its definition on $A$.
Consequently the composite is a nonzero intertwiner into $E$
with image in $A$. This argument works for all integral subgroups.
When the strict set is empty $A_0=0$ and the same projection
argument applies. When the quotient vanishes there is no nonzero
$i$, and the general lift still applies to the zero map.

## B17. Apply the dual support theorem

Now require $H=G$ and take a finite dimensional simple $G$ module
$U$ with a nonzero intertwiner from $U|_H$ into the actual quotient.
Apply B16 with $A,N$ from B15. B14 applies to the resulting map
into $E$ with image in $A$, proving that the principal Verma image
supports $U^*$. Under the same rank, line and order assumptions
as B11, let $d$ be the order at $u$. If $U^*$ is inequivalent to
the leading simple column, B14 gives zero multiplicity of $U^*$
in each symmetric power of degree at most $d$. This includes the
degree zero assertion when $d=0$. Comparing the degree of $U$
with that of its dual, the proper subgroup case of the support
statement, the geometric comparisons, specialness and the full
two-sided decomposition still require further arguments.

[The pure power transform](symmetric-dual.md) transfers the exclusion back to the original right type.

[Real coefficients](column-duality.md) transfer nonvanishing to the dual. [A detected self-dual type](right-occurrence.md) embeds in the right quotient under the stated hypotheses.
