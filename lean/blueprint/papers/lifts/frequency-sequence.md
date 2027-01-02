# Increasing indices and the first normalized output

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The finite selection](joint-selection.md) · [Thresholds](rayleigh-threshold.md)

## S2b. Unit vectors for a fixed list

Retain the real inner product space, seminorms $b_i$, finite set
$F$ and operators $T_{j,i}$ from S1e. Let $a$ be attainable for
the entire list in the sense of S2a. For each $n\in\mathbf N$
take a witness $i(n)\ge n$ and a unit $v_n$ at tolerance
$\delta_n=1/(n+1)$. The tolerances are positive and tend to zero.
Each $b_{i(n)}(v_n)$ lies between zero and $\delta_n$, as does
each residual norm for $j\in F$. Hence the seminorm values and all
these residuals tend to zero.

The indices tend to infinity since $i(n)\ge n$. A strictly increasing
subsequence of the indices can be taken by choosing each new index
of the original sequence beyond the previous position and beyond
the previous value. Write $\phi$ for the strictly increasing map
of positions so obtained. Compose all the limits with $\phi$,
which tends to infinity. We get one strictly increasing index sequence
and units for all the limits, without using a different sequence for
each label.

Apply [finite selection](joint-selection.md) with the stated uniform
bounds, symmetry, small commutators and first lower witnesses. This
gives the sequence and a real list with first value at least the given
lower bound. No application of a differential operator to the residuals
has been made.

## S5a. Normalize after applying the first operator

Along the selected indices write $b_m$ for the corresponding seminorm.
Let $v_m$ be unit vectors, $x_m$ vectors such that $x_m-\alpha v_m$
tends to zero, with $\alpha>0$. The reverse triangle inequality gives
$$
 \big|\|x_m\|-\alpha\big|\le\|x_m-\alpha v_m\|.
$$
Thus $\|x_m\|\to\alpha$. The vectors $u_m=\|x_m\|^{-1}x_m$ are
unit on a tail. At a zero denominator before that tail use the
total inverse with value zero. The reciprocal norms tend to
$\alpha^{-1}$. In particular if $b_m(x_m)\to0$, absolute homogeneity
gives $b_m(u_m)\to0$. For $x_m$ the first operator applied to $v_m$
the former limit follows from $0\le b_m(x_m)\le K b_m(v_m)$ on a
tail and $b_m(v_m)\to0$.

Let $I$ be a fixed real linear isometry into the same space. In the
unitary application it is multiplication by $\mathrm i$. Fix a label,
write $z_m$ for its output and suppose $z_m-\beta v_m\to0$. For real
linear operators $D_m$ suppose $D_mx_m-Iz_m\to0$. Put
$\gamma=\beta/\alpha$. Then
$$
 D_mx_m-\gamma I x_m
  =(D_mx_m-Iz_m)+I(z_m-\beta v_m)-\gamma I(x_m-\alpha v_m).
$$
Indeed the coefficient of $Iv_m$ on the right cancels because
$\gamma\alpha=\beta$. All three terms tend to zero by the hypotheses
and continuity of $I$. Multiplication by $\|x_m\|^{-1}$ and real
linearity give $D_mu_m-\gamma I u_m\to0$. This uses no bound on
$D_m$ applied to an error vector. For the same first output and any
set of labels this gives the limits on the very same normalized
sequence.

The required first operator, estimates for both scaled derivatives,
fixed word bounds and trace contradiction on the specified action
remain separate. Integrating the positive pair in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
precedes the final application of #809.

[Ordered expectations](frequency-words.md) describe the symbol calculation once the scaled vectors and shorter word bounds are available.

[The norm limit for each conjugation](frequency-conjugates.md) derives the coordinate lower bound from the scaled derivative test.
