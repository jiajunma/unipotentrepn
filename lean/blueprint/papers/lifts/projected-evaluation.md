# Evaluation of a projected rank-one column

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The two projections](simultaneous-projection.md) ·
[The unitary column action](column-isometry.md)

## Continuous evaluation and input

Let $I$ be finite, $V$ a complex Hilbert space and $E_V$ the Hilbert
sum of $I$ copies of $V$. For scalar columns $a,v$ define
$$
        e_v(x)=\sum_i v_i x_i,\qquad
        j_a(w)=(a_i w)_i .
$$
Both maps are complex linear by distribution of scalars over finite
sums and commutativity of complex multiplication. For the first map
each coordinate projection is continuous, as are its constant scalar
multiple and the finite sum. For the second, continuity follows
coordinate by coordinate from continuity of constant scalar
multiplication and the finite product topology on the Hilbert sum.
They give continuous real linear maps by restriction of scalars.
For $V=\mathbf C$ compose evaluation with the real part.

Let $T$ be a unitary matrix action of $K$ on the scalar columns, $U$
a unitary action on $V$, and let $R_V$ be the real restriction of the
unitary conjugation action on $E_V$. By the column action formula,
$$
 e_v(R_V(k)x)=U(k)e_{T(k^{-1})v}(x).
$$
At $x=j_a(w)$ this equals $d(k)U(k)w$, where
$d(k)=\sum_i a_i(T(k^{-1})v)_i$. Indeed evaluation of a rank-one
column commutes with taking that scalar multiple and $U(k)$ is
complex linear. If $x$ is fixed, $e_v(x)=U(k)e_{T(k^{-1})v}(x)$ for
all $k,v$. In particular the entire $K$-orbit of $e_v(x)$ lies in
the complex span of the finitely many $x_i$, by using $k^{-1}$ in
the fixed-vector identity. No assumption about connected components
is used.

## A scalar independent of the input vector

Suppose $d(k)=b(k)$ is real for every $k$. Use the column action for
the trivial representation on $\mathbf C$ and input $j_a(1)$ in the
first summand, and the action on $E_V$ and input $j_a(w)$ in the
second. The first test $x\mapsto\operatorname{Re}e_v(x)$ takes the
value $b(k)$ on each translate. The second takes the value
$b(k)U(k)w$, since the complex scalar is the image of the real number.
Apply simultaneous projection with these continuous real linear
tests. There is a single real number $c$ and a single continuous
real linear operator $L$ on $V$ such that for every $w$
$$
     (c,Lw)\in\overline{\operatorname{conv}_{\mathbf R}}\{
                       (b(k), b(k)U(k)w): k\in K\}.
$$
The scalar is the first test of its fixed projection. For every $w$,
$Lw=e_v(x)$ for a fixed column $x$ of the second action. The previous
identity gives an intertwining equation on all scalar inputs. The
weights of the approximating combinations may depend on $w$. Neither
$c$ nor $L$ does. The same result applies to any finite unitary
coefficient $f$ with $f(k^{-1})$ equal to the image of $b(k)$ by
unpacking a realization. For an empty index set both evaluations vanish.
In particular no positivity is inferred from the projection alone.

The positive lower bound on $c$ needs the translated scalar tests
and the finite-cover estimate. Complex linearity of the normalized
operator, the uniform tail bounds, the specified unitary action,
the nonzero projection and the integration statement in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) remain
separate from this real linear assertion.

The [positive normalization](column-mass.md) keeps the scalar projection in its orbit hull and applies the compact power estimate to that same vector.
