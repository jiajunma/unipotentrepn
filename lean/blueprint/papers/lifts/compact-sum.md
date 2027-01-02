# Summing the compact estimates on the prescribed space

[Chapter 30, (UF8)–(UF9)](../../src/chapters/written_givenform.tex) ·
[Local comparison](local-casimir.md) ·
[One covector for (UF3)](one-frequency.md) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810)

We give a finite covering proof of the dimension estimate
and sum only on the finite compact span of the input vector.
The final extension into one Hilbert space uses the resulting
single continuous seminorm.

## L6. A polynomial number of small compact translates

Let $K$ be a compact Lie group with Lie algebra of dimension
$l$ and an invariant Euclidean norm on that algebra. For
$0<r\le1$ put $O_r=\{\exp X: |X|\le r\}$. Then $K$ is
covered by at most $C_K r^{-l}$ left translates of $O_r$.
When $l=0$ take all the points of the finite group.

Otherwise choose a small closed cube $B$ about zero in the
Lie algebra, small enough that
$$
        (x,y)\longmapsto\log(\exp(-x)\exp y)
$$
is defined and smooth on a neighborhood of $B\times B$.
It vanishes at $y=x$ so its norm is bounded by $C|y-x|$
on that product, by the derivative in $y$ and convexity.
Divide each side into at most $C'/r$ equal intervals so
every small cube has diameter at most $r/\max(C,1)$.
For its center $x$ the exponential image of that small
cube lies in $\exp(x)O_r$. Finitely many translates of
the exponential of the original open cube cover $K$ by
compactness, proving the bound. These translates include
all components without a connectedness assumption.

## L7. A dimension estimate from one sum of characters

Let $K_1,\ldots,K_l$ be orthonormal for this norm and set
$D_K=1-\sum_j K_j^2$. For each finite-dimensional simple
unitary compact type $E$ write $n_E=\dim E$ and denote by
$d_E$ the scalar of $D_K$. The scalar exists because the
basis sum is invariant under the full group. For each vector
$w$ the sum of the squared compact derivative norms equals
$(d_E-1)\|w\|^2$ by skew symmetry, in particular $d_E\ge1$.
Take any finite list of pairwise inequivalent types with
$d_E\le T$, $T\ge1$, and write
$$
           D=\sum_E n_E^2,\qquad
           f(k)=\sum_E n_E\operatorname{tr}(E(k)).
$$
By Cauchy–Schwarz and the derivative identity, the operator
norm of $dE(X)$ is at most $|X|\sqrt{T}$. Integrating along
$t\mapsto\exp(tX)$ gives $\|E(\exp X)-1\|\le1/2$ whenever
$|X|\le r=1/(2\sqrt{T})$. Thus
$\operatorname{Re} f(k)\ge D/2$ on $O_r$.

For normalized Haar measure the mean of $|f|^2$ is $D$.
Indeed the mean of $E\otimes\overline{E'}$ is the projection
onto intertwiners from $E'$ to $E$. It fixes invariants and
takes values in them by translation. Its trace is one for
equal simple types and zero otherwise by the kernel, image
and scalar endomorphism tests over $\mathbf C$. With the
$N$ translates supplied by L6 we have
$$
      D^2/4\le\sum_{j=1}^N |f(k_j^{-1}k)|^2
                  \quad(k\in K),\qquad D^2/4\le ND .
$$
The empty list is harmless. Otherwise cancel $D$ to get
$$
       \sum_{d_E\le T} n_E^2
                        \le 4 C_K\,2^l T^{l/2}.             \tag{L6}
$$
The uniform estimate for finite lists proves finiteness
of the entire set in the indicated range since each
summand is at least one. In particular it is unnecessary
to bound derivatives of every element of a regular
coefficient space.

Equivalently, in the finite direct sum representation on
the spaces of linear maps $E'\to E$, take $n_E n_{E'}$
copies of each summand. The resulting character is $|f|^2$.
By [F1](fixed-operator.md) applied to left multiplication
on operators, a single net of convex combinations of the
representation matrices converges to projection onto the
invariants. Indeed start at the identity operator, for which
orthogonal projection onto maps with invariant image is
postcomposition by that projection. Its trace is $D$.
The same combinations of the translated characters above
also tend to $D$ for each fixed $j$, since $k_j^{-1}$
acts identically on the invariant image. This proves the
same inequality by finite averaging if preferred.

## L8. One seminorm for all output types

Take the original group and action of (2.2), with the
compact frame and height of (UF1). Assume one simple
quotient $r:M\to S$ has a positive pair form, and write
$U$ for the unitary completion of [I5](polar.md).
Choose **one** compact projection $e$ with $eS\ne0$.
Let $T=r e^F:F\to eS$ be the continuous operator of
[L5](local-casimir.md). Applying (UF1) to $\|T(\cdot)\|$
gives $a\ge0$ and a continuous seminorm $q$ on $F$.
The height is unchanged on either side by the compact
group and dominates the matrix entry norms and inverse
norms in the defining coordinates. If using the radial
height, each absolute logarithm of a singular value is
at most $\log H(g)$, so the exponential of the sum is
bounded by a fixed power of $H(g)$. Finite covers use
the defining matrix downstairs and the sector upstairs.
Thus these height conventions all give (UF1) after
adjusting the exponent and seminorm. By (UF2) we get
$$
           p(r(v))=\sup_g H(g)^{-a}\|eU(g)r(v)\|
                                 \le q(v)\quad(v\in M).      \tag{L7}
$$
The supremum uses the one chosen projection throughout.

Now take **any** compact type $E$ and $w=e_E^U r(v)$.
It belongs to $S$, hence is smooth. With $c$ the scalar
of $Z$, skew symmetry gives
$$
        \sum_i\|dU(Y_i)w\|^2
                       =(2(d_E-1)-c)\|w\|^2 .
$$
Indeed subtracting the noncompact squared norms from the
compact ones gives $c\|w\|^2$. For $w\ne0$ this also forces
$c$ to be real. Thus $L(w)\le C_0 d_E\|w\|$ with the single
constant $C_0=1+\sqrt{2+|c|}$. On $S$ every full invariant
trace word acts by a scalar by [P4a](projection.md) and
simplicity. The compact multiplicities and derivatives
are the ones of I5. Apply [S8](one-frequency.md) with
$R=C_0 d_E$ to obtain $\|w\|\le C_1 d_E^b p(w)$ for one
natural $b$ independent of $E$. The harmless loss of a
half power in the derivative bound keeps the exponents
integral.

For the character projection $p(e_E^U u)\le n_E^2 p(u)$.
Indeed it is the integral of $n_E\overline{\chi_E(k)}U(k)$,
and $p$ is compact invariant and continuous. On each finite
compact span the formula follows by the same trace calculation
as in L7 and conjugation invariance of the character. For
$v\in M$, the pair map $r$ commutes with $D_K$ and on
the target $e_E^U D_K^m=d_E^m e_E^U$. Apply (L7) to
$D_K^m v$ and multiply by $d_E^{-m}$ to get
$$
   \|e_E^U r(v)\|\le
        C_1 n_E^2 d_E^{\,b-m}\,q(d\pi(D_K^m)v)
                           \qquad(m=0,1,\ldots).             \tag{UF8}
$$
All seminorms $q\circ d\pi(D_K^m)$ are continuous on $F$
by [the word derivative argument](../ac/passage.md).

## L9. Finite sums, extension and the original Hermitian form

Choose $m=b+l+1$. In a band $2^j\le d_E<2^{j+1}$,
(L6) bounds the sum of the coefficients $n_E^2 d_E^{b-m}$
in (UF8) by
$$
       4C_K 2^l\, 2^{(j+1)l/2} 2^{-j(l+1)}
                   \le C_2\,2^{-j}\qquad(j\ge0).
$$
Each $r(v)$ for $v\in M$ has just finitely many compact
types. Sum by the triangle inequality over these types.
The upper bound on any finite sum of $2^{-j}$ is two.
Consequently
$$
                  \|r(v)\|\le
             2C_1 C_2\,q(d\pi(D_K^m)v)\quad(v\in M).
$$
This works for $l=0$ too. The entire dependence on $v$
is through one continuous seminorm.

Since $M$ is dense in the given Fréchet space $F$, any
sequence there tending to $v\in F$ has a Cauchy image
under $r$. Its limit in $\mathcal H$ is independent of
the sequence by the same inequality on differences.
This defines the continuous linear extension $J$ with
the same bound. For every $E$, $e_E^U J=T_E$ on $F$
by continuity, since this holds on $M$. Thus for
$v\in M$ and $g$ arbitrary,
$$
          e_E^U J\pi(g)v
              = T_E\pi(g)v=e_E^U U(g)Jv .
$$
Vanishing of every compact projection of the difference
implies orthogonality to their ranges. Those ranges span
the dense pair $S$. Hence $J\pi(g)v=U(g)Jv$ on $M$ and
then on $F$ by continuity for fixed $g$. This step
does not assert that $\pi(g)$ preserves $M$.

The kernel of $J$ is closed and invariant. The map is
nonzero since $r$ is onto a simple pair. By irreducibility
on the original space the kernel is zero, so $r$ is now
injective as well. For the convention conjugate linear
in the first slot, take
$$
                    B(x,y)=\langle Jx,Jy\rangle .
$$
Its diagonal is real nonnegative and positive away from
zero. It is jointly continuous and invariant under the
given group, including the prescribed action of every
component and sheet. These are exactly the hypotheses
together with simplicity in [series_unitary_simple](../../../CombUnipotent/Theory/JAMSSeriesIsometry.lean).
The form linear in the first slot is $Q(x,y)=B(y,x)$.
It satisfies the [unitarizability predicate](../../../CombUnipotent/Unitary/Whittaker.lean)
in [JAMS.form_iff](../../../CombUnipotent/Theory/JAMSUnitarity.lean)
on the original space. Its completion is identified by
$J$ with the given $\mathcal H$ since $J(M)=S$ is dense.

This proves the positive-quotient implication. It requires
the original smooth action, moderate growth, irreducibility,
the packet ideal and compact-finite hypotheses used in
[the quotient argument](forms.md), and the positive pair
form on that quotient. Construction of the positive pair
form in the various families is a separate step.
