# One scalar block in the unitary rows of Table 2.1

[A-2.1](../THEOREM21.md) · [I34 and I36](unitary-columns.md) · [AI2–5](../ac/type-induction.md) · [#406](https://github.com/jiajunma/unipotentrepn/issues/406) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I81. The rank on the signed orbit before testing the ideal

Use either unitary row. Let $M$ be a finite-length
admissible pair at the smaller signature, with its actual
sector. Suppose its good symbol is bounded by a partition
with rows $e_1\ge e_2\ge\cdots$, padded by zeros. Use
normalized induction with the **trivial** character of
one complex linear block of size $a>0$. The compact
model is that of (8) in [AI2](../ac/type-induction.md),
including the phase on the cover. Write $I$ for the induced pair.

The symbol of $I$ is bounded by the rows
$d_i=e_i+2[i\le a]$. For every signed top $F$ of this
shape let $E(F)$ keep the generator of each row shortened
back to $e_i$ and omit zero lengths. Then the weak ranks
satisfy
$$
                          m_F(I)=m_{E(F)}(M).
$$
Here rank is generic length or equivalently the sum of
the ranks of the reduced layers of the symbol on that
orbit. Missing coefficients have rank zero.

Use [AI2–3](../ac/type-induction.md) with the scalar
line in degree zero. The true compact-finite pair has
finite length. Its symbol class is the specialization
of the primary family (9). In this case the primaries
are $0,s,-s$ after rescaling the parameter, with sizes
the residual size and $a,a$. The two nonzero primaries
have zero nilpotent endomorphism. For each power $j$
choose $j$ greatest columns of the union of the residual
columns and $a,a$. In each primary count the number
chosen, with the columns selected in order, extending
by zero if necessary. The product of the corresponding
powers of $X,X-s,X+s$ has rank bounded by the sum
of all unchosen heights by restriction to the three
primaries. Thus the upper minors hold on the reduced
closure over the entire Levi bound and at $s=0$ give
the required equations on $X^j$. In particular the
special fibre is bounded by $d$.

We detail the rank specialization, including the case
of an input with several layers. Filter the input by
powers of the ideal of the reduced bound. The filtration
is finite, homogeneous and equivariant. For each quotient
use [S2](../ac/specialization.md) on the punctured
family of the layer. The module there is killed by
the ideal of that family, by the primary frame description
of AI2, and so is any finite equivariant lattice inside
it. Multiplication by $s$ is injective on the lattice.
The equality of classes in (L2) is first on the whole
nilpotent cone. By S1 it descends to the common support
bound and gives equality of open orbit classes there.
In detail the sum of the special modules is an actual
module. The equality of actual classes gives equality
of supports by deleting successively the open orbits
outside one support, using the length test and the
closed inclusion lemma of S1. Hence the bound applies
to the actual symbol as well.

Fix a point $x$ of $F$. The family contains the path
on each generator of the corresponding sign given by
multiplication by $T$ on
$$
       \mathbf C[s,T]/\big(T^{e_i}(T^2-s^2)^{[i\le a]}\big)
                   \qquad(d_i>0).
$$
Give the powers alternating signs. Multiplication is
odd, including at $s=0$. At $s\ne0$ the zero-primary
projector is even, and the two other primaries are
interchanged by the grading. Hence the old generators
retain their signs and the graded dimensions of the
residual space are the required ones. This is the
unitary path of AI4. All points of that signed orbit
occur since the family is invariant. Near $x$ invert
a maximal nonzero minor of each power, taking size
zero to give the unit. The upper minors above and
[Y2](../ac/minors.md) give the reduced orbit equations
in the special ring. Conversely a function zero in
that ring vanishes at all nearby orbit points by the
paths. The two local ideals agree.

The lattice modulo $s$ is therefore killed by the
reduced orbit equations locally. On the orbit it is
locally free, since a basis at one generic point extends
on a nonempty open after clearing denominators and
then translates to every point. Over the local ring
of the family lift a basis. It generates by Nakayama.
For a relation every coefficient must be divisible
by $s$. Division gives another relation by injectivity
on the lattice. The relation module is finite and
equal to its multiple by $s$, hence is zero. Thus
the lattice itself is free there. Restrict this free
module to the path over $\mathbf C[s]_{(s)}$. Its
generic rank is the rank of the residual layer at
$E(F)$ by the primary evaluation of AI2, since the
compact linear line has rank one. One can choose
the primary frames after a field extension and a
further square root for the cover. The ranks over
a field do not change under extension. There is
only one evaluated fibre, even when the new heights
equal old ones. This proves the displayed equality
by summing the layers. At zero residual dimension the
residual fibre is the whole symbol of the given sector
on that space. A block of size zero, when used as
the empty flag, gives identity induction.

## I82. Which signs attain this rank

Keep I81. Given a signed residual diagram $E$, lengthen
the first $a$ rows by two, choosing their order at
ties and the sign of each new length-two generator.
There is always a choice. Each lengthened row is now
strictly longer than every unchanged row. Thus the
choice can be read back as a signed diagram by deleting
two kernel letters in each of the first $a$ rows,
omitting rows which disappear. Within a final tie all
original lengths are equal and either all or none were
lengthened. This proves that the outputs over $E$ are
precisely the diagrams with $E(F)=E$. Each adds
$(a,a)$ to the signature. By I81 all occur with the
old rank for a nonzero coefficient, and no output
over a missing coefficient occurs.

Here is a check against the actual interface of
[the signed support theorem](../../../CombUnipotent/Unitary/Saturation.lean).
For a generator of sign $\epsilon$ and length $d$,
$x^j$ on the two domain signs counts the first
$(d-j)_+$ letters beginning at $\epsilon$. Sum these
pairs to get $P_j$, exactly
[powers](../../../CombUnipotent/Unitary/Profile.lean)
on the list of generator counts indexed by length
minus one. Use the full unsigned column list to fix
its length, with no trailing zero columns.
For the singleton block list $[a]$ the bounds are
$$
  P_j(F)\le P_j(E)+(a,a),\qquad
  P_{j+2}(F)\le P_j(E).
$$
They follow by deleting a terminal segment of at most
two alternating letters on each lengthened row in
the first test, and by dropping the additional two
letters before comparing in the second. Later bounds
follow from the second one by monotonicity.

Suppose only the merged shape and these inequalities
are given. Put $q=e_{a+1}$, the number of residual
columns strictly higher than $a$. For $j\le q$ the
unsigned totals in the first test are equal. Indeed
all $a$ selected rows have old length at least $j$.
For $j\ge q$ the totals in the second test are equal,
since every unselected old length is at most $j$.
Both coordinates in each such test are therefore
equal, including the two tests at $q$. This recovers
every $P_j(E)$ from $F$. The difference
$P_j-P_{j+1}$ counts the letters at distance $j$
from the kernel end on rows longer than $j$. Subtract
the next difference with signs interchanged to get
the generator counts in length $j+1$. Thus $E=E(F)$.
This is the one-block specialization of the two
inequalities and the pivot equalities, including a
pair inserted before ties. It also applies at $q=0$.

For the application in [I34](unitary-columns.md) take $a=k$ at least the residual
first column height. The target $D_F$ specified there
has exactly this form. Hence its coefficient in the
induction in (UT7) is the old rank one. For I36 repeat
the rule on the **successive** symbols. Each step has
a nonempty output over each previous nonzero diagram
and distinct inputs have disjoint outputs. The deck
action is unchanged by the phase splitting of (8).
After the central character is computed there, the
symbol bound is exactly the one required in
[I40–41](packet-growth.md). No annihilator saturation
formula for a general simple pair is needed at either
use.
