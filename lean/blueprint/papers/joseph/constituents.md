# Sign twist on the right constituents of a double cell

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H11](lefschetz.md#h11-the-sign-and-the-order) ·
[Character of the quotient](cell-quotient.md) ·
[Constituent task](https://github.com/jiajunma/unipotentrepn/issues/858)

## A finite group trace

Let $A$ be a representation of a finite group $G$ on a finite dimensional
complex vector space. In any finite basis write $M(g)$ for its matrix and
$X^*$ for conjugate transpose. Set
$$
                  P=\sum_{g\in G} M(g)^* M(g).
$$
Each $M(g)$ has two-sided inverse $M(g^{-1})$. Its action on column
vectors is injective, so each summand is positive definite. The set of
summands is nonempty since it contains the term at the identity. Thus $P$
is positive definite and is a unit. This argument also works on the zero
space, where there are no nonzero vectors to test.

For each $h$ multiply the displayed sum on the left by $M(h)^*$ and on
the right by $M(h)$. The new summands are $M(gh)^* M(gh)$ and right
multiplication by $h$ permutes the finite group. Consequently
$$
             M(h)^* P M(h)=P,\qquad
             M(h)^*=P M(h^{-1}) P^{-1}.
$$
Take traces. Conjugation by a unit preserves the trace and conjugate
transpose conjugates it. The trace of the matrix in a basis is the
trace of the operator. Therefore
$\chi_A(h^{-1})=\overline{\chi_A(h)}$.

## The two characters

Work with a finite Coxeter system $W$ and its longest element $b$.
Let $V_i$ denote the right restriction of the product component through
$i$ for the signed basis $c$. By duality the entry at row $j$, column
$i$ for the group element $p$ equals
$$
              \sum_{x\in W} T_j(x)c_i(p_1^{-1}xp_2).
$$
Both factors at every $x$ are integers viewed in $\mathbb C$, so this
sum is fixed by complex conjugation. This also holds when a diagonal
entry is replaced by zero outside the component. Summing the diagonal
entries shows that $\chi_{V_i}$ is fixed by conjugation. The trace lemma
therefore gives $\chi_{V_i}(g^{-1})=\chi_{V_i}(g)$. Substituting in the
character formula for the double cell gives
$$
                   \chi_{V_{bi}}(g)=e(g)\chi_{V_i}(g)
$$
for $e(g)=(-1)^{\ell(g)}$. The length parity identity makes $e$ a
homomorphism to the multiplicative monoid of $\mathbb C$, with $e(1)=1$
and $e(g)^2=1$. This proof requires no choice of irreducible labels and
works for each product and for the trivial group.

## Multiplicities and order

For every finite dimensional test representation $X$ put
$m_i(X)=\dim_{\mathbb C}\operatorname{Hom}_W(X,V_i)$. The project's
[averaging formula](../../../CombUnipotent/Specht/CoindCosets.lean) gives
$$
  m_{bi}(e\otimes X)
   = \operatorname{mean}_{g\in W}
       e(g)\chi_{V_i}(g)e(g^{-1})\chi_X(g^{-1})=m_i(X).
$$
The equality is first in $\mathbb C$ and descends by injectivity of the
natural number cast. The sign factors cancel by multiplicativity.
Replacing $i$ by $bi$ gives $m_i(e\otimes X)=m_{bi}(X)$ since $b^2=1$.
If the test comes from an entry of a resolution, this dimension is its
resolution multiplicity. Any other label whose action is isomorphic
to $e\otimes X$ has the same multiplicity by invariance of characters
under isomorphism. For irreducible $X$ a nonzero multiplicity says
precisely that its type occurs.

Use the convention that the constituent relation from $X$ to $Y$ is
witnessed by indices $i,j$ with $m_i(X)\ne0$, $m_j(Y)\ne0$ and a path
from $i$ to $j$ for the two factors. This convention records the order
of the arrows, so its opposite gives the same reversal assertion.
Send a witness to $(bj,bi)$. The two multiplicity equalities give the
twisted occurrences there and reversal of the two-sided paths supplies
the relation from $e\otimes Y$ to $e\otimes X$. Conversely a witness
$(k,l)$ for the twisted relation gives $(bl,bk)$ for the original
relation by the second multiplicity formula and the same reversal of
paths. This proves the equivalence. It does not use an assumption of
order reversal or of uniqueness of an attached cell. Identification
with the geometric action and transfer to the ambient parameters in the
paper require their own comparisons.
