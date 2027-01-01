# The defining height in the compact test

[The written application (UF1)–(UF3)](../../src/chapters/written_givenform.tex) ·
[Positive frequency #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Translation of the test](height-change.md)

Let $R$ be a group homomorphism into the multiplicative monoid
of complex square matrices on a finite index set. In particular
$R(g^{-1})$ is the inverse of $R(g)$. The action can factor through
a quotient of a covering group. The norm here is the Hilbert–Schmidt
norm in the specified orthonormal coordinates. Write
$$
       s(X)=\|X\|_{\rm HS}^2,\qquad
       H(g)=1+s(R(g))+s(R(g^{-1})).
$$
The two squares are nonnegative. Thus $H\ge1$, and inversion
interchanges the two squares. The defining entry sums give
$s(1)=n$ in dimension $n$, also seen by taking the trace of
$1\,1^*$. Consequently $H(1)=1+2n$. If $R$ is continuous,
continuity of the norm and of group inversion gives continuity
of $H$.

The Hilbert–Schmidt norm satisfies
$\|XY\|\le\|X\|\|Y\|$ by Cauchy–Schwarz in the intermediate
coordinate and summation over rows and columns. Squaring gives
$s(XY)\le s(X)s(Y)$. Apply this once to $R(g)R(h)$ and once to
$R(h^{-1})R(g^{-1})$. For nonnegative $a,b,c,d$,
$$
  (1+a+b)(1+c+d)-(1+ac+db)=a+b+c+d+ad+bc\ge0 .
$$
This gives $H(gh)\le H(g)H(h)$.

Let $i:K\to G$ be a homomorphism such that
$R(i(k))R(i(k))^*=1$ for every $k$. Multiplying $X$ on the
right by $D=R(i(k))$ preserves $s(X)$ since
$\operatorname{tr}(XD(XD)^*)=\operatorname{tr}(XX^*)$.
The same equation applied to $k^{-1}$, or the inverse relation
$R(i(k^{-1}))D=1$, gives $D^*D=1$. Thus left multiplication also
preserves $s(X)$ by cyclicity of trace. The inverse term of the
height uses left multiplication by $R(i(k^{-1}))$. This proves
right invariance of $H$ and inversion gives left invariance.

Apply the [right translation identity](height-change.md) to this
height and the actual unitary action on the full group, with given
contractive projection and nonnegative exponent. The supremum test
is unchanged by every $i(k)$, even when $H(i(k))>1$. This includes
the trivial group, the empty matrix and exponent zero. The compact
action on the representation is retained on all covering sheets.
The matrix representation alone supplies no nonzero projection or
frequency bound. These and the positive pairing of
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
remain separate inputs.

The [finite column action](coefficient-action.md) realizes simultaneous scalar and vector tests for F1 and F2 while retaining the full compact group.
