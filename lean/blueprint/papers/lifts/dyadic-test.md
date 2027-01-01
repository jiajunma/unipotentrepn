# The dyadic reduction of (UF3)

[Compact projection test](compact-test.md) ·
[Written proof](../../src/chapters/written_givenform.tex) ·
[Projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809)

Take the real normed space of smooth vectors with the ambient norm.
Completeness is unnecessary. Let $p,L\ge 0$ be positively homogeneous
real functions there. In the application they are the compact test and
the maximum of the first derivatives, with empty maximum zero.
Assume the fixed-radius estimate, meaning that at each $R\ge1$
there is a real $A$ for which $L(v)\le R\|v\|$ implies
$\|v\|\le A p(v)$. This is a separate analytic input.

For $n\ge0$ use the estimate at $2^n$. Choose $m$ with $2^m>A$.
Nonnegativity of $p$ allows $2^m$ in place of $A$. Well-ordering
gives a least such natural exponent $c(n)$ for each $n$.
For arbitrary $u$ this implies
$$
 \|u\|\le 2^{c(n)}p(u)+(2^n)^{-1}L(u).
$$
Indeed if $L(u)\le2^n\|u\|$, the first summand suffices, and the
other is nonnegative. Otherwise the second summand alone is larger
than $\|u\|$, and the first is nonnegative.

If $c(n+1)\le c(n)+B$ for all $n$, induction gives
$c(n)\le c(0)+nB$. For any $R\ge1$ choose $k$ with
$2^k\le R<2^{k+1}$ and take $n=k+1$. Then
$R\le 2^n\le2R$, also when $R=1$. The estimate at $n$ applies,
and its constant is at most
$2^{c(0)}(2^n)^B\le 2^{c(0)+B} R^B$. This proves (UF3) in this case.

Otherwise, for each $i$ some $n\ge i$ has $c(n+1)>c(n)+i$.
Indeed the finitely many $c(r+1)$ for $r<i$ have a common natural
upper bound by induction, starting at zero and adjoining one value
at a time. A bound on the tail together with this finite bound would
yield a global bound. Minimality at $n+1$ therefore gives $v$ with
$L(v)\le2^{n+1}\|v\|$ and $2^{c(n)+i}p(v)<\|v\|$.
In particular $\|v\|>0$. Put $w=\|v\|^{-1}v$. Its norm is one.
Positive homogeneity gives $L(w)\le2^{n+1}$ and
$2^{c(n)+i}p(w)<1$. Thus $h=(2^n)^{-1}$ and $C=2^{c(n)}$ satisfy
$hL(w)\le2$ and $Cp(w)<(2^i)^{-1}$.
Choosing such $n_i,w_i$ for every $i$ yields $h_i\to0$ because
$n_i\ge i$. The all-vector estimate above uses exactly these same
$C_i,h_i$. This provides the normalized witnesses and the uniform
comparison needed for the subsequent limiting argument. Ruling out
this alternative requires further analysis.
