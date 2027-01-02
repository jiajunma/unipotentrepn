# Ordered expectations on the common invariant space

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Simultaneous witnesses](frequency-sequence.md) ·
[The threshold](rayleigh-threshold.md)

## S6a. A single letter and the tail of a word

Use a complex inner product space $V$, with the inner product linear in
the second variable. Take the common invariant space on which the
infinitesimal operators act. It need not be complete. At index $n$ let
$D_{n,i}$ be complex linear operators on that space and $u_n$ unit
vectors. Require skew symmetry for all pairs of vectors there. For
$a=(i_1,\ldots,i_j)$ let $D_{n,a}$ mean the ordered product, with first
letter acting last and the empty product the identity. Prepending $i$
therefore applies $D_{n,i}$ to the output of the tail.

Fix real values $\xi_i$ and put $z_i=\mathrm i\xi_i$. Assume
$e_{n,i}=D_{n,i}u_n-z_i u_n\to0$ for each $i$. For a word $a$ whose
output $v_n=D_{n,a}u_n$ is bounded, the inner product with $e_{n,i}$
tends to zero, since for any bound $M$ its absolute value is at most
$\|e_{n,i}\| M$. For each such tail, skew symmetry gives the exact
formula
$$
  \langle u_n,D_{n,i}v_n\rangle
     = z_i\langle u_n,v_n\rangle-\langle e_{n,i},v_n\rangle .
$$
Indeed $\langle z_i u_n,v_n\rangle=\overline{z_i}\langle u_n,v_n\rangle$
and $\overline{z_i}=-z_i$. Hence a limit $c$ for the expectation of the
tail gives the limit $z_i c$ for the longer word. No derivative is
applied to an error term.

Fix $r\ge0$ and assume for each word of length strictly less than
$r$ that its outputs on $u_n$ have a bound independent of $n$. The
bound may depend on the word. Write $s(a)=\prod_{i\text{ in }a}\xi_i$,
counting repetitions and viewing each factor as complex. By induction,
for every $a$ of length $j\le r$ one has
$$
          \langle u_n,D_{n,a}u_n\rangle
                \longrightarrow \mathrm i^j s(a).
$$
The empty expectation is one by normalization. In the induction step the
tail has length less than $r$, so the preceding formula applies. Its
factor $z_i$ produces exactly the extra power of $\mathrm i$ and
the factor $\xi_i$ in $s(i,a)$. The case $r=0$ uses only the empty
expectation.

## S6b. Scaling a scalar identity

Let $B_{n,i}$ be skew symmetric and let $h_n$ be real with $h_n\to0$.
Set $D_{n,i}=h_n B_{n,i}$. The new operators are skew symmetric because
complex conjugation fixes $h_n$. By induction $D_{n,a}x=h_n^j B_{n,a}x$.
This uses linearity to pull the tail power through the first operator.
For $j\le r$, multiplying the scaled expectation by $h_n^{r-j}$
therefore gives $h_n^r$ times the unscaled expectation. No division
or nonvanishing of $h_n$ is required.

Suppose the hypotheses of S6a hold for this scaled family. Take a finite
index set $F$, words $a_t$ of lengths $j_t\le r$, complex coefficients
$c_t$, and a fixed scalar $b$ satisfying
$$
              \sum_{t\in F} c_t B_{n,a_t}u_n=b u_n
                       \quad\text{for every }n .
$$
Apply the inner product with $u_n$ on the left, distribute over the
finite sum and use its unit norm. Multiplication by $h_n^r$ gives
$$
       \sum_{t\in F} c_t h_n^{r-j_t}
                  \langle u_n,D_{n,a_t}u_n\rangle = h_n^r b.
$$
For $j_t=r$ the factor $h_n^{r-j_t}$ equals one at every index.
For $j_t<r$ it tends to zero while the expectation converges by S6a.
Take the limit of the finite sum. If $r>0$ the right hand side tends
to zero. Uniqueness of limits yields
$$
           \mathrm i^r\sum_{t\in F,\ j_t=r} c_t s(a_t)=0 .
$$
Cancel the nonzero power of $\mathrm i$. This proves the vanishing of
the full degree-$r$ symbol, including repeated letters, an empty set
of terms and zero scales. It does not assert the existence of the
required scalar identities.

For the real group application one still has to supply the common
domain, skew action, bounds for the shorter words, approximate
eigenvectors, the scalar trace identities and the matrix interpretation
of their symbols. Construction of the nonzero projected vector and
positivity of the integrated pairing remain separate.

[The symmetrized trace calculation](frequency-traces.md) gives the finite list of trace identities.
