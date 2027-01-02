# A single rank-one element and its translates

[Counting v4, C-3.22](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Column comparison #878](https://github.com/jiajunma/unipotentrepn/issues/878) ·
[The first nonzero operator](projected-degree.md) ·
[Central fibres](incomplete-rows.md)

## Multiplicity and simplicity

Let a finite group $H$ act by $P$ on a finite-dimensional complex
vector space $V$. Write $P(a)$ for the extension to the group algebra
$A=\mathbf C[H]$. Suppose $v\ne 0$, $\ell:V\to\mathbf C$ is a nonzero
linear functional and
$$
                   P(c)x=\ell(x)v\qquad(x\in V)              \tag{N23}
$$
for $c\in A$. We use neither a scalar product nor a nonzero
trace of $P(c)$.

Put $U_v=Av$, a subrepresentation of $P$. It contains $v$ by
the identity action. It consists of the vectors $P(a)v$ because
the span of one element over $A$ consists exactly of its scalar
multiples. In particular any invariant subspace containing $v$
contains $U_v$. Invariance under $H$ implies invariance under $A$
by linearity, or by applying the intertwining identity to the
inclusion of the subspace.

Choose $x$ with $\ell(x)=1$. Indeed a nonzero value can be divided
out over the field. Take the
[equivariant projection](../../../CombUnipotent/JInduction/JGenerateProject.lean)
$R$ from $V$ onto $U_v$. Its construction uses finiteness of $H$
and averaging over the complex numbers. Since it fixes $v$,
$$
               P(c)Rx=R(P(c)x)=Rv=v.
$$
Thus $\ell(Rx)=1$ by cancellation of $v$. In particular the row
does not vanish on $U_v$ even in the case $\ell(v)=0$.

If $f:U_v\to V$ intertwines, apply it to the same equation inside
$U_v$. Write $z=Rx$ as a vector of $U_v$. The restricted action on
$z$ is the vector $v$ of $U_v$, as seen by the injective inclusion.
Consequently
$$
              f(v)=P(c)f(z)=\ell(f(z))v.
$$
For each $a\in A$ the intertwining equation gives
$f(P(a)v)=P(a)f(v)$. Thus $f$ is this scalar times the inclusion
on the entire space. The inclusion is nonzero since $v\ne0$.
For a direct dimension proof take the linear functional
$F(f)=\ell(f(z))$ on the space of intertwiners, with the fixed
$z$ chosen above. Linearity follows by evaluating sums and scalar
multiples at $z$ and then applying $\ell$. For every $f$, the
pointwise scalar just computed equals $F(f)$ since $\ell(z)=1$.
Two maps with the same value of $F$ therefore agree at every vector,
so their underlying linear maps agree and hence the intertwiners
are equal. Conversely $F(t i)=t$ for the inclusion $i$ and each
complex $t$, by the same unit value. Thus $F$ is a linear isomorphism
onto the scalar field. It follows that
$\dim\operatorname{Hom}_H(U_v,V)=1$.

Apply this calculation after composing any endomorphism of $U_v$
with the inclusion. By injectivity the endomorphism is scalar.
For each invariant subspace of $U_v$ the same finite group
projection theorem gives an equivariant projection with that image.
If its scalar is zero the subspace is zero. If the scalar is nonzero
the projection is surjective. Since $U_v$ contains the nonzero vector
$v$, this proves simplicity. Thus the preceding dimension is its
actual multiplicity.

## Testing equality in the ambient space

Let $d\in A$ act by $x\mapsto m(x)w$ with $w,m$ nonzero. We claim
$$
     U_v=U_w\quad\Longleftrightarrow\quad
            \ell(P(h)w)\ne 0\quad\text{for some }h\in H.       \tag{N24}
$$
If the spaces are equal, a vector on which $\ell$ takes the value
one belongs to $U_w$, by the projection calculation above. If all
displayed values vanished, the linear functional
$a\mapsto\ell(P(a)w)$ on $A$ would vanish on the singleton basis,
hence on all of $A$. This contradicts the chosen vector.

Conversely a nonzero value puts $v$ in $U_w$. Indeed $P(h)w$
lies there, hence so does its image under $P(c)$, and we divide
by the nonzero scalar. Thus $U_v\subseteq U_w$. To see equality
inside $V$ directly, take the equivariant projection onto $U_v$.
On $U_w$ its restriction is a scalar times the inclusion by the
calculation applied to $d$. Since it fixes the nonzero $v$ in $U_w$
the scalar is one. Thus all of $U_w$ lies in its image $U_v$.
Interchanging the two triples proves equivalence to the reversed
nonzero test using $m$.

Only the two given operator identities and their nonvanishing are
used. Their proof for the signed basal elements, control of the
two cell actions, the identification of special types and the
remaining bimodule components belong to
[#721](https://github.com/jiajunma/unipotentrepn/issues/721).

[Column separation and paths](column-paths.md) give the sandwich criterion, propagation and directness in the same representation.
