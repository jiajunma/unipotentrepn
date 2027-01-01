# Support of every column and the minimum set of labels

[Counting (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The support test #873](https://github.com/jiajunma/unipotentrepn/issues/873) ·
[Individual left spans](row-ideal.md) · [Intrinsic columns](generated-lift.md)

## The common kernel

Let $G$ be finite and $S$ a simple representation on a nonzero
finite-dimensional complex vector space $Z$. Use the normalized lift
$\mathcal L_S$ to the group algebra $A=\mathbf C G$. For $j$ in a
finite set $J$ take any $c_j\in A$. Let $I_c$ be the span of the
individual left translates and write $D(z)=(S(c_j)z)_j$. The
following test uses the given list itself, even with repetitions,
zero actions or a nonfaithful representation:
$$
 \mathcal L_S(B)\in\sum_j I_{c_j}
       \quad\Longleftrightarrow\quad \ker D\subseteq\ker B. \tag{O29}
$$
Indeed, $I_{c_j}$ is the range of right multiplication by $c_j$.
If $D(z)=0$ then $S(y c_j)z=S(y)S(c_j)z=0$. For this fixed $z$ the
annihilating elements form a subspace, so every element of the sum
kills $z$. Since $S(\mathcal L_S(B))=B$, this proves necessity.

Conversely, choose a linear right inverse $r$ for $D$ with target
restricted to its range. It exists by lifting a basis of that range.
For each $z$, the difference $r(Dz)-z$ is in $\ker D$. Consequently
$B r(Dz)=Bz$. Extend the linear map $Br$ on the image to a linear
map $F:Z^J\to Z$ by extending a basis. We obtain $B=FD$.
Write $\iota_j$ for the insertion in the $j$th coordinate and set
$B_j=F\iota_j$. Since $\sum_j\iota_j(x_j)=x$ for every $x\in Z^J$,
evaluation at $Dz$ gives $B=\sum_j B_j S(c_j)$. Linearity and the
two-sided action identity at left multiplier one now give
$$
 \mathcal L_S(B)=\sum_j\mathcal L_S(B_j)c_j. \tag{O30}
$$
Each term lies in the appropriate summand. If $J$ is empty the
product is the zero space and the test says exactly $B=0$.

## Uniform support for a section

Take any complex vector space $U$ and $b:Z\to U$ linear. Then
$\mathcal L_S(Tb)$ is in the same sum for every $T:U\to Z$ if
and only if $b$ kills $\ker D$. Sufficiency follows from (O29)
since every linear map takes zero to zero. Conversely, if $D(z)=0$
but $b(z)\ne0$, a linear functional $\ell$ with $\ell(b(z))=1$
exists by extending a basis of the line. Choose $w\ne0$ in $Z$.
Then $T(u)=\ell(u)w$ contradicts (O29) at $z$. In particular set
$b=qi$ for an inclusion $i$ and row map $q$ on the full ambient
space. Neither injectivity of $i$ nor a splitting of $q$ is required
for this equivalence.

## Retained row labels

Let $(e_d)_{d\in I}$ be a basis of $U$ with $I$ finite, and suppose
$b$ has a section $a$. For each $j\in J$ take a label $l(j)\in I$
and a nonzero $v_j\in Z$ such that
$$
          S(c_j)z=(b(z))_{l(j)}v_j .
$$
The set of all columns has the required support exactly when $l$ is
surjective. If every index occurs, the vanishing of all actions forces
all coordinates of $b(z)$ to vanish by cancellation against each
nonzero $v_j$. If $d$ is missing then $z=a(e_d)$ has $b(z)=e_d$,
and all listed coordinates are zero. The uniform criterion excludes
support for all columns. Thus the number of retained generators is
at least $|I|$. If all labels occur, choose a preimage for each index.
Restriction to those representatives still realizes every index and
gives a supported list of size $|I|$. This argument includes $U=0$,
when every column vanishes and a label map into the empty set already
has empty domain. It concerns generators of left ideals, independently
of the number of vectors needed after taking a quotient. Identification
of the actual basal rows with this coordinate system and the geometric
kernel remains in [#721](https://github.com/jiajunma/unipotentrepn/issues/721).

The [supported restriction](supported-quotient.md) descends to a strict quotient when the rows act as prescribed on the entire ambient space.
