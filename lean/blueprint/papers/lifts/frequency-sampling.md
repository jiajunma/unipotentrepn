# From the finite test operators to a common first output

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The three vector spaces I30](frequency-application.md) ·
[The sequence test S2b](frequency-sequence.md) ·
[The output test S5b–c](frequency-output.md)

## S5d. Selection on the complex invariant domain

Use the action, the inclusion $J:W\to V$, the height, the compact
projection and the basis derivatives $D_i$ of S5c. In particular $J$
is complex linear and isometric for the inherited norm. No completeness
of $W$ is needed. Keep the nonnegative sequences $h_n,C_n$, with
$h_n\to0$, and the test estimate of S5c at every index. Set
$b_n(v)=C_n p(Jv)$. The triangle inequality for $p$ and linearity of
$J$ give subadditivity because $C_n\ge0$. Nonnegativity and absolute
real homogeneity follow from F5 and S5b.

Index the finite family of complex linear operators $T_{j,n}$ by
one distinguished index $*$ and one index per member of the real Lie
basis. Write $A_n=T_{*,n}$. From a common index $N$ on assume each
operator is symmetric for the Hilbert product on $W$, has norm bound
$M$ and satisfies $b_n(T_{j,n}v)\le K b_n(v)$, with $M,K\ge0$.
Bound all commutators on $v$ by $\epsilon_n\|v\|$ with
$\epsilon_n\to0$. Suppose there are unit inputs $w_n$ with
$b_n(w_n)\to0$ and, eventually,
$\operatorname{Re}\langle A_n w_n,w_n\rangle\ge c$ for some $c>0$.

Restrict scalars on the operators to $\mathbb R$ and take the real
part of the inner product. The norm is unchanged, and taking real
parts of the symmetry identities gives real symmetry. Apply S2b to
the entire finite index set, including $*$. All the displayed
inequalities and convergences are exactly its hypotheses. We obtain
real $\lambda_j$, a strictly increasing index map $k$ tending to
infinity and units $v_m$ with
$$
 c\le\lambda_*,\qquad b_{k(m)}(v_m)\to0,\qquad
 T_{j,k(m)}v_m-\lambda_jv_m\to0\quad\text{for every }j.
$$
The distinguished index is present even for an empty Lie basis.
Replace $m$ by $m+N$ in $k$ and $v$. Since an increasing map of the
natural numbers dominates the identity, the new indices all lie in
the required tail. The shift tends to infinity and preserves all
the convergences, simultaneously for every $j$.

## S5e. The same indices for every derivative and word

Assume, from $N$ onwards, the first output estimates of S4. For
each direction $i$ the error in
$h_n D_i A_n y-\mathrm i T_{i,n}y$ is bounded in norm by
$r_n\|y\|$ with $r_n\to0$. For each word of length strictly below
the defining matrix size, assume the norm of that ordered word in
the $h_n D_i$ applied to $A_n y$ is at most $B_w\|y\|$. The
constant may depend on the word.

On the selected sequence use $x_m=A_{k(m)}v_m$ and
$z_{im}=T_{i,k(m)}v_m$. The common eigenvalue limits give the two
approximations of S5b, with $s=\lambda_*>0$ and $t_i=\lambda_i$.
The derivative error is bounded by $r_{k(m)}$ because $v_m$ is a
unit. Squeezing the norm between zero and this bound gives the
required vector limit. The same substitution gives the uniform
bound $B_w$ on each shorter word, including the empty word if the
size is positive. The first operator estimate on $b$ gives the
required comparison with $K b_{k(m)}(v_m)$. Precompose $h,C$ and
the test estimate with this one index map. The limit of $h$ is
unchanged. Skew symmetry, the transport identity, and the scalar
equations on all of $W$ are independent of the index. Thus S5c
excludes these simultaneous data.

This implication keeps the fixed action and projection, the scalar
equations, the bad sequence and the estimates on the test operators.
It does not construct the local averaging operators or justify their
estimates on the smooth domain. Integrated positivity in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) is a
separate prerequisite for the application.

[The dyadic argument](frequency-polynomial.md) yields the conditional bound for all radii. [Small compact paths](frequency-compact-path.md) supply the fixed radius approximations under the stated compact hypotheses.
