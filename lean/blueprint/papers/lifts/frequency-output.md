# Passing the first output to the domain test

[Projection bound](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Selection and normalization](frequency-sequence.md) ·
[The invariant domain](frequency-domain.md)

## S5b. One choice of units

Keep the two spaces, inclusion, full group actions, height, projection
and operators $D_j$ of the domain test. Work in the real inner
product space underlying the complex domain $W$ when normalizing.
Multiplication by $\mathrm i$ is a real linear isometry since
$|\mathrm i|=1$. The functions
$$
             b_n(w)=C_n p(Jw)
$$
are nonnegative and absolutely homogeneous for real scalars.
Indeed embed the scalar into $\mathbb C$, use complex linearity
of $J$ and homogeneity of $p$, and take the absolute value.

Let $v_n$ be units in $W$ with $b_n(v_n)\to0$. Let $x_n,z_{jn}$
be outputs in $W$, with real $s>0$, $t_j$ and $K$ such that
$$
 x_n-s v_n\to0,\qquad z_{jn}-t_j v_n\to0,\qquad
 h_n D_j x_n-\mathrm i z_{jn}\to0,\qquad
 b_n(x_n)\le K b_n(v_n)
$$
where the last inequality holds eventually. Use the finite family
normalization result on the underlying real space, the maps
$h_nD_j$ restricted to real scalars and the isometry just described.
For $u_n=\|x_n\|^{-1}x_n$ and $\xi_j=t_j/s$ it gives
$\|u_n\|=1$ eventually, $b_n(u_n)\to0$ and
$$
   h_n D_j u_n-(\mathrm i\xi_j)u_n\to0.
$$
Here real multiplication by $t_j/s$ commutes with the complex
structure, giving exactly the indicated scalar. No bound is
required on the derivative of a vector known only to tend to zero.

## S5c. The same tail for all words

As $\|x_n\|\to s>0$ the inverse norms converge to $1/s$.
Choose $N$ so that for all $n\ge N$ the normalized vector has
norm one and $\|x_n\|^{-1}\le 1/s+1$. Both conditions are
independent of the word. For a fixed ordered word $w$ in the
scaled operators each factor is complex linear and hence commutes
with the real normalizing scalar. Inducting on its length gives
$$
 \|w(h_nD)u_n\|=\|x_n\|^{-1}\|w(h_nD)x_n\|.
$$
The empty word acts by the identity. If the rightmost factor is
bounded by $K_w$, then for $n\ge N$ the displayed product is at
most $(1/s+1)|K_w|$. Thus bounds on the unnormalized first output
for lengths below the defining dimension give all the shorter
word estimates required on the same normalized tail.

Assume the scalar equations for every vector of $W$ in the
prescribed positive degrees with the same scalar for a fixed
degree. Evaluate them on $u_{n+N}$. Apply the domain contradiction
to the sequences $u_{n+N},h_{n+N},C_{n+N}$ and the same $\xi$.
The original norm estimate holds for every vector at each shifted
index. The sign conditions are unchanged and all limits persist
since $n+N\to\infty$. This excludes the displayed output data
under the given hypotheses, including when the family of
directions is empty.

The construction of those outputs, their derivative and word
bounds, the realization of the invariant domain and the scalar
equations on it are still needed. This implication keeps the
specified compact projection and action. Integration and
positivity in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
remain separate.

[Common selection](frequency-sampling.md) supplies the first output estimates from a finite family of test operators.
