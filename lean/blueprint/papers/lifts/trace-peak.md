# A strict peak from the full compact action

[Weighted projection](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The mass estimate](concentrated-power.md) ·
[Simultaneous estimates](simultaneous.md)

Let $D$ act by complex linear isometries on an inner product space
$V$. Choose a nonempty finite family $(v_i)_{i\in I}$ of unit vectors
and suppose every orbit map for these vectors is continuous. Set
$n=|I|>0$ and
$$
 b(k)=\frac{1}{4n}\sum_i\|v_i+D(k)v_i\|^2 .
$$
For an arbitrary finite family of continuous maps $f_i:X\to V$
and any finite index set $S$, the function
$\sum_{i\in S}\|f_i(x)\|^2$ is continuous by composition with
the norm and the square, followed by finite addition. This includes
the empty sum. Here we take $f_i(k)=v_i+D(k)v_i$ and divide by
the constant $4n$. This is continuous and nonnegative by its definition. For each
$i$, expansion of squared norms gives
$$
 \|v_i+D(k)v_i\|^2+\|v_i-D(k)v_i\|^2=4.
$$
Summing gives $4n(1-b(k))=\sum_i\|v_i-D(k)v_i\|^2$. Hence $b\le1$,
and equality holds exactly when every $v_i$ is fixed, since a finite
sum of nonnegative terms vanishes exactly when all the terms vanish.
In particular $b(1)=1$. Applying $D(k)$ to the sum vector for $k^{-1}$
gives $D(k)v_i+v_i$, so $b(k^{-1})=b(k)$.

For an orthonormal basis $(v_i)$ and faithful $D$, if $k$ fixes
every basis vector then the linear parts of $D(k)$ and $D(1)$
agree on a basis, hence agree everywhere. Equality of the isometries
and faithfulness give $k=1$. Thus $b(k)<1$ for all $k\ne1$.
More generally, for any two families $x_i,y_i$ in $V$,
$$
 \sum_i \|x_i+y_i\|^2=\sum_i \|x_i\|^2+
 2\sum_i\operatorname{Re}\langle x_i,y_i\rangle+\sum_i\|y_i\|^2 .
$$
Indeed each squared norm expands in this order. Distribute the
sum twice and take the real constant $2$ outside. For $x_i=v_i$
and $y_i=D(k)v_i$ both outside sums equal $n$ by norm preservation,
so their total contribution is $2n$.
The trace in this basis is $\sum_i\langle v_i,D(k)v_i\rangle$.
Expanding the first sum of squares and taking real parts gives
$$
 b(k)=\frac12+\frac{\operatorname{Re}\operatorname{tr}(D(k))}{2n}.
$$
This is the coefficient required for F2 on the entire compact group.
In particular the finite cover and power selection apply on every
open identity neighbourhood when the group is compact. If the chosen
faithful representation has dimension zero then the group is trivial.
Adding a trivial line gives a faithful action on a nonzero space in
that case as well. The choice of a faithful finite-dimensional action,
the realization of powers as complex coefficients and the translation
estimate are separate inputs to the approximation.

For each power a [finite coefficient](matrix-test.md) gives the test on the entire compact group, including its components.
