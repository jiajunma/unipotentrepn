# Finite simultaneous selection

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The threshold](rayleigh-threshold.md) · [One step](rayleigh-step.md)

## S1e. Stability from the old errors

Use a real inner product space $V$ and real linear maps $T_{j,i}$
for $j$ in a finite set $F$ and $i$ a natural number. Each $b_i$
is a nonnegative subadditive absolutely homogeneous function on $V$.
On a common tail $i\ge N$ suppose $T_{j,i}$ is symmetric and
$$
 \|T_{j,i}v\|\le M\|v\|,\qquad
 b_i(T_{j,i}v)\le K b_i(v),\qquad
 \|(T_{k,i}T_{j,i}-T_{j,i}T_{k,i})v\|\le e_i\|v\|
$$
for $j,k\in F$, with $M,K\ge0$ and $e_i\to0$. For $E\subseteq F$
and a real function $a$ on the labels, the old error condition is
$$
 R(E,a;i,v,\delta)\quad\Longleftrightarrow\quad
 b_i(v)\le\delta,\qquad
 \|T_{k,i}v-a_kv\|\le\delta\quad(k\in E).
$$
This condition is monotone in $\delta$ and ignores the values of $a$
off $E$.

Fix $j\in F$, any real $\beta$ and set $D_i=T_{j,i}-\beta I$,
$C=M+|\beta|$ and $L=K+|\beta|$. Take $t>0$ with $tC\le1/2$.
The centered estimate gives $\|D_i x\|\le C\|x\|$ and
$b_i(D_i x)\le L b_i(x)$. Given $\delta>0$ take $\tau>0$ small
enough that
$$
  2(1+tL)\tau\le\delta,\qquad
  2(1+tC+t)\tau\le\delta .
$$
For example take the minimum of the two corresponding quotients,
whose denominators are positive. Choose a tail past $N$ on which
$e_i\le\tau$. For a unit $v$ satisfying the old errors at $\tau$
let $z$ be the normalization of $v+tD_i v$. By the
[one-step bounds](rayleigh-step.md) we have
$b_i(z)\le 2(1+tL)b_i(v)\le\delta$.
For each $k\in E$ set $A_i=T_{k,i}-a_k I$. Its commutator with
$D_i$ equals the given commutator of the original operators.
The norm of its value at $v$ is at most $\tau$. Consequently
$$
 \|A_i z\|\le 2\big((1+tC)\|A_i v\|+t\tau\big)
            \le 2(1+tC+t)\tau\le\delta .
$$
The tail and $\tau$ work at once for all old labels. This proves
the precise stability hypothesis of the threshold argument, including
when $E$ is empty. No norm bound on $b_i$ itself is used.

## S2a. A first lower bound and the whole family

Suppose $R(E,a)$ is attainable in the sense of the threshold
argument. Its extension for $T_{j,i}$ supplies a real $\beta$ such
that adding the error $\|T_{j,i}v-\beta v\|\le\delta$ still gives
an attainable condition. If $j$ is outside $E$, change $a$ only at
$j$ to $\beta$. For any witnesses of the extended condition the new
function agrees on $E$, and the new label has the additional bound.
Thus the condition for $E\cup\{j\}$ is attainable. If $j\in E$,
keep the old function and use $E\cup\{j\}=E$.

Fix $j_0\in F$. Assume that for every starting index and every
positive tolerance a unit vector on that tail has $b_i(v)$ at most
the tolerance and $(T_{j_0,i}v,v)\ge c$. This follows, for example,
from given unit vectors $w_i$ with $b_i(w_i)\to0$ and that lower
bound eventually, by taking a common tail. The empty family is
attainable using those witnesses. Apply the first threshold selection
to get a real $\beta\ge c$ for $j_0$. The constant function $\beta$
on labels realizes attainability for the singleton.

For each $E\subseteq F$ containing $j_0$ we now obtain an attainable
list with $a_{j_0}\ge c$. Induct by adjoining the finite set of
remaining labels to the singleton. At each new label the extension
preserves the value at $j_0$. This also covers the singleton family
and $c=0$, and in particular retains a strictly positive lower bound
when $c>0$.

The conclusion concerns the simultaneous errors for arbitrary
accuracy and starting index. Passing to a sequence, applying it to
the actual rescaled tests on smooth vectors, obtaining the trace
equations and excluding the exceptional alternative require the
corresponding additional arguments.

[Increasing indices and normalization](frequency-sequence.md) give the common witnesses and the quotient formula on the first output.
