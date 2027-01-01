# Transport of the two regular bases in E8

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[E8](exceptional.md#e8-the-unique-dual-cell) ·
[H1](canonical.md) · [H11](constituents.md) ·
[Transport](https://github.com/jiajunma/unipotentrepn/issues/860)

Let $e:W\to W'$ be a group isomorphism and $f:B\to B'$ a bijection
of the simple indices such that $e(s_i)=s'_{f(i)}$. We compare the
two equal-parameter regular modules with the same Laurent variable.
Only the comparison of the finite regular bases and their characters
below needs finiteness. Throughout, $e_*$ reindexes the standard
coordinates by $e$. In particular $(e_*u)_{e(x)}=u_x$.

## Canonical columns

The word comparison in F3 gives $\ell'(e(x))=\ell(x)$ and
$e(x)\le e(y)$ exactly when $x\le y$ in strong Bruhat order.
The two bar operators commute with $e_*$ by the same comparison.
For any column satisfying the conditions of H1 at $y$, its image
is therefore fixed by the second bar and has coefficient one at
$e(y)$. Write an arbitrary other index as $e(x)$. The coefficient
vanishes outside the required order interval by order reflection,
and for $x\ne y$ it has only strictly positive powers. By uniqueness,
$e_*C_y=C'_{e(y)}$. This proves equality of every Laurent entry,
so evaluation at one and extension to the complex numbers give
$T'_{e(y)}(e(x))=T_y(x)$. Length preservation also identifies
the two signs. The longest element condition
$\ell(ub)+\ell(u)=\ell(b)$ transports by writing every $u'$ as
$e(u)$ and using multiplicativity. Thus a longest element $b$
maps to the longest element. The signed dual formula then gives
$c'_{e(y)}(e(x))=c_y(x)$ by using the column comparison at $by,bx$.

## Matrices and cells

Now let both groups be finite. Use the regular action on functions
$R(p)u(x)=u(p_1^{-1}xp_2)$. For $p'=(e(p_1),e(p_2))$ its value on
a transported function at $e(x)$ is the original value at $x$,
since $e$ preserves products and inverses. The dot product of
two such functions is unchanged by the bijection of summation
indices. For the $c$ basis the coefficient from $i$ to $j$ is
$\langle T_j,R(p)c_i\rangle$, and for $T$ it is
$\langle c_j,R(p)T_i\rangle$, with the bilinear dot product.
Both matrices therefore agree at the reindexed entries.

In particular an edge for the full product on the $c$ basis
transports in both directions. Send a witnessing pair by $e$ in
both factors or choose preimages of both coordinates. A path goes
to a path by induction, with the empty path giving reflexivity.
For the converse use the inverse identification, which sends
$s'_{j}$ to $s_{f^{-1}(j)}$, and transport the path back.
The mixed-path lemma identifies product reachability with the two
separate factors, so two-sided reachability is equivalent.
Taking both directions also identifies cell membership. Applying
the order reversal of H11 before transport shows that $i$ reaches
$j$ exactly when $e(bj)$ reaches $e(bi)$. In particular $x\mapsto
e(bx)$ sends the entire cell through $i$ onto that through $e(bi)$.
Its inverse on indices is $x'\mapsto b e^{-1}(x')$, since $b^2=1$.

## Right components

On a component through $o$, each summand of the right character is
the diagonal entry at $(1,g)$ for an index in the component, and
zero elsewhere. Both membership and the matrix entry agree at the
transported index. Summing along $e$ proves
$\chi'_{e(o)}(e(g))=\chi_o(g)$. Replacing $o$ by $bo$ and applying
H11 gives $\chi'_{e(bo)}(e(g))=(-1)^{\ell(g)}\chi_o(g)$.

For a finite-dimensional complex representation $X'$ of $W'$, the
multiplicity on the component through $e(o)$ is the mean of
$\chi'_{e(o)}(g')\chi_{X'}((g')^{-1})$. Reindex the mean by $e$.
The first factor was just computed. The second is the character of
the pullback at $g^{-1}$ by the definition of restriction.
Thus $m'_{e(o)}(X')=m_o(e^*X')$. Applying the longest multiplicity
formula on $W'$ gives
$m'_{e(bo)}(\epsilon'\otimes X')=m_o(e^*X')$.
For two tests, transport both indices witnessing the constituent
relation. The two multiplicities and reachability give a witness
on the other side. Conversely write both indices as images and
read the equivalences backwards. Combining with H11 on $W'$ reverses
the order for the two sign twists. These arguments also apply when
the only index is the identity or when the groups are products.

The calculation concerns actual regular quotients. Identifying the
projective basis in H10, the ambient cells of L9, their descent
collections and the separation of special members are separate
steps in the application of E8.
