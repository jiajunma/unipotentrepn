# Recovering the normalized action from evaluation

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Operators on the values](evaluation-law.md) ·
[Compact orbit](radical-conjugate.md)

## J107. Descent through evaluation

Let $G$ be locally compact Hausdorff and let $Q$ be the locally
compact parabolic with its subgroup topology. Keep the complete
groups in the normalized section model $S$ of the compact picture.
Write $f_y$ for the section attached to $y\in Y$, $E(y)=f_y(1)$
and $N(q)$ for the normalized operator on $X$. Assume that $E$
is a quotient map of topological spaces.

Evaluation at the identity is continuous on the space of continuous
maps with the compact-open topology. The realization $y\mapsto f_y$
is continuous linear, so $E$ is continuous even without the quotient
hypothesis. In particular any continuous map $b:X\to Y$ satisfying
$E b=\mathrm{id}_X$ suffices for that hypothesis. Surjectivity then
follows by taking $b(x)$, and for every $U\subset X$ with $E^{-1}U$
open, its inverse image under $b$ is $U$, hence open. Conversely
$E^{-1}U$ is open whenever $U$ is open, by continuity of $E$.
No linearity or equivariance of $b$ is required.

For $q\in Q$ and $y\in Y$, covariance at the identity gives
$N(q)E(y)=f_y(q)$. The map $(q,y)\mapsto(f_y,q)$ to
$C(G,X)\times G$ is continuous by continuity of realization and of
the subgroup inclusion. Joint evaluation is continuous by local
compactness of $G$, so $(q,y)\mapsto N(q)E(y)$ is continuous.
To descend, curry this last map in the variable $q$. The continuous
map $Y\to C(Q,X)$ is constant on the fibres of $E$ by the formula
above. For every $x$ a lift exists and gives continuity of
$q\mapsto N(q)x$. The resulting map $X\to C(Q,X)$ is continuous
by the quotient topology. Uncurrying is continuous by local
compactness of $Q$. Thus $(q,x)\mapsto N(q)x$ is jointly continuous.
This is the product descent theorem for the second factor.

Surjectivity of $E$ also gives the full Levi law by the argument
on [section values](evaluation-law.md). In detail, covariance
gives $N(1)E(y)=E(y)$ and
$N(qr)E(y)=f_y(qr)=N(q)N(r)E(y)$. These hold on all of $X$.
The positive square roots of the modulus multiply, have value
one at the identity and never vanish. Cancelling these factors
gives the two operator identities for the chosen Levi lifts.

## J108. Application at the compact velocity

Keep all the hypotheses, choices and jets in J106 except its Levi
law and its joint continuity hypothesis at the compact velocity.
Require quotient evaluation for the selected sections and continuity
of the parabolic factor $p$ at zero. At $(0,u)$ the map
$(t,x)\mapsto(p(t),x)$ is continuous by the two coordinate tests.
Compose with J107. This proves the exact continuity hypothesis of
J106. Its Levi law also follows from J107. Applying J106 with the
same frame, decomposition, factorization, jets and forward
derivatives gives its formula, including the same trace on the
compact orbit and the same factor of one half.

The reasoning applies at $u=0$ and on the zero space. It makes no
choice of a component or lift of the compact group and requires no
nonempty radical frame. Constructing the sections with quotient
evaluation in the paper's model, their local factorization and jets,
and the weak cycle comparison with multiplicities remain open.

[A compact jet in the section space](radical-lifted-velocity.md) also suffices for the same half trace formula.
