# A polynomial estimate from one family at the dyadic scales

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The finite sample](frequency-sampling.md) ·
[The uniform estimate S8](one-frequency.md) ·
[Dyadic alternative](../../../CombUnipotent/Unitary/UFAppliedAlternative.lean)

## S8a. Input on the original action

Use the full native group, its given irreducible unitary action $U$
on $V$, the nonzero contractive projection $P$, the height $H\ge1$
with the product bound and the test $p$ at exponent $\alpha\ge0$.
Keep the common invariant domain $W$, the complex linear isometry
$J:W\to V$, the group action there, the skew operators $D_i$ with
the adjoint transport law and the symmetrized identities up to
the defining matrix size from S5e. Set $L(x)=\|(D_i x)_i\|_\infty$.
Assume the fixed-radius finite dimensional approximations of
[the radius lemma](../../../CombUnipotent/Unitary/UFAppliedRadius.lean)
for $J$ over the reals, $p$ and $L$ at every $R\ge1$.

Write $h_n=2^{-n}$. Supply a single family $A_{j,n}$ of complex
linear operators on $W$, indexed by $*$ and the directions, with
the following properties for all $n\ge N$. Keep $M,K\ge0$, $c>0$
and real error sequences $\delta_n,r_n\to0$.

* The operators are symmetric, $\|A_{j,n}x\|\le M\|x\|$ and
  $p(JA_{j,n}x)\le Kp(Jx)$ for every $x$. Every commutator on $x$
  has norm at most $\delta_n\|x\|$.
* On every unit $x$ with $h_n L(x)\le2$ the real part of
  $\langle A_{*,n}x,x\rangle$ is at least $c$.
* Each $h_nD_iA_{*,n}-\mathrm i A_{i,n}$ on $x$ has norm at most
  $r_n\|x\|$. For each word shorter than the defining matrix size
  assume a uniform bound $B_w\|x\|$ for that ordered word in the
  $h_nD_i$ applied to $A_{*,n}x$.

These hypotheses concern the operators at each scale. They refer
neither to a sequence violating the desired bound nor to its dyadic
constants.

## S8b. Selection of the scales and proof of the bound

The map $L$ is nonnegative and homogeneous for positive real scalars.
Indeed each derivative is complex linear, real scaling is scaling by
the complex image of the same real number, and the tuple norm is
homogeneous. This also holds for the empty tuple. Restrict scalars
on $J$ to the reals. The projection, irreducibility and approximation
hypotheses now give the dyadic alternative on $W$. Its first branch is
the desired inequality. In the other branch take the supplied scales
$n(i)\ge i$, constants $C_i=2^{b(n(i))}$ and unit inputs $w_i$.
For $i\ge N$ the estimates at $n(i)$ apply, since $n(i)\ge N$.
They give the same $c$ for $w_i$ by $h_{n(i)}L(w_i)\le2$.
The constants $C_i$ are positive and
$$
 0\le C_i p(Jw_i)<2^{-i}.
$$
The squeeze theorem gives $C_i p(Jw_i)\to0$. The all-vector
inequality on this branch is
$\|x\|\le C_i p(Jx)+h_{n(i)} L(x)$ for all $i,x$.

As $n(i)\to\infty$, the two error sequences still tend to zero on
these indices. Multiply the test bound at $n(i)$ by $C_i\ge0$ and
commute the two real scalars. Every word uses its original bound on
the whole tail. The same operators and input sequence now satisfy
all hypotheses of S5e. Its contradiction excludes this branch.
Consequently there exist $C>0$ and $b\in\mathbb N$ such that for
all $R\ge1$ and $x\in W$,
$$
 L(x)\le R\|x\|\quad\Longrightarrow\quad
 \|x\|\le C R^b p(Jx).
$$
The statement includes the zero vector. This is (UF3) on the
specified action under the listed hypotheses. Establishing those
hypotheses for the intended completion, the actual averaging
operators, the compact spectral summation and the integrated
positivity of [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
are separate steps.
