# The leading column is self-dual

[Counting 3.22(a), L9](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[Separation](degree-separation.md) ·
[The actual right quotient](right-quotient.md) ·
[Dual degrees](symmetric-dual.md) ·
[Task #888](https://github.com/jiajunma/unipotentrepn/issues/888)

## B21. Real coefficients at the simple label

Let $G$ be the Weyl group. Use the Verma basis $b$ and the simple
basis $s$ of the coherent family space at the given parameter.
For any $g,j\in G$, the coordinate of $b_g$ at $s_j$ is a natural
composition number at the chosen regular shift by
[the direct matrix formula](../../../CombUnipotent/Annihilator/SimpleFamily.lean).
It is therefore fixed by complex conjugation. For $s_u=\sum_g a_g b_g$
put $y=\sum_g\overline{a_g} b_g$. In the $s_j$ coordinate the latter
sum gives
$$
 \sum_g\overline{a_g}s_j^*(b_g)
 =\overline{\sum_g a_g s_j^*(b_g)}
 =\overline{\delta_{uj}}=\delta_{uj}.
$$
The sum is finite. Thus $y=s_u$. Applying the $b_g$ coordinate gives
$\overline{a_g}=a_g$. This uses no reality condition on the parameter.

## B22. Support of the contragredient

Let $P$ be any complex representation of a finite group $G$ on $X$.
For real coefficients in the above sense put
$M=\sum_g a_g P(g)$ and $M^\vee=\sum_g a_g P^\vee(g)$, where
$P^\vee(g)f=f\circ P(g^{-1})$. If $M^\vee=0$, evaluation at any
$x$ against every functional gives $\sum_g a_g P(g^{-1})x=0$.
We show $M=0$ without choosing a basis or a positive form on $X$.

For $x\in X$ and a linear functional $f$ set
$F(h)=f(P(h)x)$ and $B(h)=f(P(h)Mx)$. Thus
$B(h)=\sum_g a_g F(hg)$. For an arbitrary pair of functions $F,B$
on $G$, finite summation and the bijection $h\mapsto hg$ give
$$
 \sum_h\left(\sum_g a_g F(hg)\right)\overline{B(h)}
 =\sum_h F(h)\overline{\sum_g a_g B(hg^{-1})}.
$$
Indeed the summand on the left with fixed $g$, written with the new
index $h$, is $a_g F(h)\overline{B(hg^{-1})}$. Conjugation fixes
$a_g$, so summing over $g$ gives the right side. For the functions
above, $\sum_g a_g B(hg^{-1})$ equals the value of $M^\vee$ on
$f\circ P(h)$ evaluated at $Mx$, hence vanishes. The left side is
$\sum_h B(h)\overline{B(h)}$. Taking real parts gives a sum of
nonnegative squared norms. Its term at $1$ vanishes, so $f(Mx)=0$.
Linear functionals separate points over a field. This proves the
claim and, by contraposition, nonzero action on $X$ gives nonzero
action on its dual. Expanding a group algebra element into the
singletons gives exactly these two action formulas.

## B23. The leading type and the right constituent

Assume the full integral subgroup, the rank-one formulas, the two
internal line conditions and the order bounds of B11. Put $d$ equal
to the order at $u$ and $S$ equal to the actual leading column.
The rank-one operator at $u$ is $v\otimes f$ with $v,f\ne0$.
By the [generator calculation](../../../CombUnipotent/JInduction/JOccImage.lean)
its restriction to $S$ takes some vector to the nonzero column
generator. The Verma element of $s_u$ lies in the principal image.
By B21 and B22 that very element acts nontrivially on $S^\vee$.
This proves support of $S^\vee$, even when $f(v)=0$.

The first column is simple and occurs once in degree $d$. Its dual
is simple by the annihilator argument. By B20 the multiplicity of
$S^\vee$ in degree $d$ is also one. If it were inequivalent to $S$,
separation for this supported simple type would give zero in that
degree. Hence $S^\vee\simeq S$. Only the endpoint of the separation
range was used, including when $d=0$.

Now take a finite dimensional simple $U$ with nonzero intertwiner
into the right quotient and positive multiplicity in some symmetric
power of degree $e\le d$. If $U^\vee$ were inequivalent to $S$,
B20 applied to the quotient would make that multiplicity zero.
Choose an equivalence $p:U^\vee\to S$. Then
$x\mapsto (y\mapsto p^{-1}(y)(x))$ is an equivalence $U\to S^\vee$
by evaluation into the double dual and transposition of $p^{-1}$.
It intertwines because
$p^{-1}(S(g^{-1})y)(x)=p^{-1}(y)(U(g)x)$.
Compose with the preceding self-duality to obtain $U\simeq S$.
This identifies early right constituents under the given hypotheses.
It does not identify the geometric rank and line data, prove the
general subgroup case or determine the whole bimodule.
