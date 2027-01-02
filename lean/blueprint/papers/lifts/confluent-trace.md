# From the list trace to a pole witness

[A-2.1](../THEOREM21.md) · [#382](https://github.com/jiajunma/unipotentrepn/issues/382) · [#383](https://github.com/jiajunma/unipotentrepn/issues/383) · [#385](https://github.com/jiajunma/unipotentrepn/issues/385) · [#386](https://github.com/jiajunma/unipotentrepn/issues/386)

This is the singular step between [Z3](../ac/trace.md) and
[L1–4](../ac/order.md) for the [half-neutral bound](../parabolic/trace.md).
It uses formal moments of a central quotient. No global character
of a representation is involved. The two variables below serve
different purposes. The parameter line has variable $x$. Dilation
of the Cartan, after taking the coefficient in $x$, has variable $t$.

## I182. The specified line through the actual weight

Write $r$ for the Cartan dimension, $H$ for a diagonal element with
independent entries $h_j$, and $\eta$ for the shifted parameter. In
the [list formula](../../../CombUnipotent/Howe/WeylListTrace.lean)
take **all** $n$ entries of the doubled list divided by two in type A.
In the [skew functional](../../../CombUnipotent/Theory/JAMSNeutralFunctional.lean)
take the first $r=\lfloor n/2\rfloor$ coordinates with the same division.
The negative mirror entries do not enter again. Assume the indicated
list lengths, the skew size condition where applicable and a proper
stable ideal over this character. Here $\eta-\rho$ is the highest
weight used in evaluating the center. Keep $\eta$ in the alternant.

Set $C(y)=\prod_{\alpha>0}y(\alpha^\vee)$ and
$A_y(H)=\sum_w\det(w)\exp((wy)(H))$. The determinant is on the
whole weight space. Set $m=\#\{\alpha>0:\eta(\alpha^\vee)=0\}$.
The root table of Z2 gives $\rho(\alpha^\vee)\ne0$ at every root.
Hence
$$
 C(\eta+x\rho)=x^m R(x),\qquad
 R(0)=\prod_{\eta(\alpha^\vee)=0}\rho(\alpha^\vee)
      \prod_{\eta(\alpha^\vee)\ne0}\eta(\alpha^\vee)\ne0,
$$
both products over positive roots. This is exactly the
[residual product](../../../CombUnipotent/Howe/WeylResidue.lean).
Let $P_d(x)=\sum_w\det(w)((w\eta)(H)+x(w\rho)(H))^d$, the
[line moment](../../../CombUnipotent/Howe/WeylContinuation.lean).
Then
$$
 A_\rho(H)\sum_{k\ge0}\tau_\eta(H^k)/k!
   =\frac{C(\rho)}{R(0)}[x^m]A_{\eta+x\rho}(H).                 \tag{1}
$$
Indeed Z3 divides each homogeneous polynomial coefficient by
the root product. Replacing it by the coroot product multiplies
the two products by the same nonzero scalar. On the line a
divisible polynomial $P_d=x^m R\,Q_d$ has zero coefficients below
$m$ and $[x^m]P_d=R(0)Q_d(0)$. Conversely the list identity in
degree $d$, divided by $d!$, is (1) in that degree. Its binomial
convolution is the product on the left since
$\binom dk/d!=1/(k!(d-k)!)$. Equality at all diagonal elements
gives polynomial equality in $H$ by interpolation. This also
explains how to use the existing theorem one degree at a time.
We allow $[x^m]P_d=0$. In particular $m$ counts vanishing
denominator factors and places no nonvanishing requirement on
any individual moment.

## I183. The coefficient with signed repetitions

Here $\eta$ is real. For $r=0$ take the numerator and both products
in (1) equal to one. Otherwise permute the rows and, outside A,
make sign changes so that equal values in A, or equal absolute
values elsewhere, form consecutive blocks. Write
$$
 b_i=\delta_i\eta_{\pi(i)},\qquad v_i=\delta_i\rho_{\pi(i)},
 \qquad \epsilon=\prod_i\delta_i .
$$
In A all $\delta_i=1$. Elsewhere take $b_i\ge0$ and choose either
sign at a zero. Both entries of each affine row have undergone
the same change. Put $y=b+xv$. The coroot product on $y$ is
$$
 \begin{array}{c|c}
 A & \prod_{i<j}(y_i-y_j)\\
 B,C,D & \prod_{i<j}(y_i^2-y_j^2)\,L(y)
 \end{array}
 \qquad
 L_B=2^r\prod_i y_i,\quad L_C=\prod_i y_i,\quad L_D=1 .
$$
These are the paired and individual coroots in Z2. The factor
relating the original product to this product is
$\operatorname{sgn}(\pi)$ in A and D, and
$\operatorname{sgn}(\pi)\epsilon$ in B and C.

Put $E(y)_{ij}=e^{y_i h_j}$ and similarly use $S$ for sinh and $T$
for cosh. After removing the **same** factor from the original
alternant we obtain respectively
$$
 \det E(y),\qquad 2^r\det S(y),\qquad
 2^{r-1}\big(\det T(y)+\epsilon\det S(y)\big)
$$
for A, B or C, and D. Indeed expand the permutations by rows.
Summing over independent signs with their product gives twice
sinh per row. In D use half the sum of the unrestricted sign sum
and the sum weighted by the product of signs. Each reversed row
in the latter determinant negates it. This includes $D_1$, where
the Weyl group is trivial.

For a block of size $s$ and value $b$ the following table gives
the required row orders $k$ and the slope factor $V_b$. Use
$V(w)=\prod_{i<j}(w_j-w_i)$ within that block.

| Block | Orders | $V_b$ |
|---|---|---|
| A at any value, or a positive skew value | $0,1,\ldots,s-1$ | $V(v)$ |
| B or C at zero | $1,3,\ldots,2s-1$ | $(\prod_i v_i)V(v^2)$ |
| D at zero, cosh | $0,2,\ldots,2s-2$ | $V(v^2)$ |

In the first line the slopes are distinct, since equality would
make $\rho$ vanish on a coroot of difference or sum type. At skew
zero the squares are pairwise distinct for the same reason. Only
B and C require nonzero individual slopes, and their individual
coroots give this. In particular a zero slope in D is harmless.

To verify the table expand each row $g((b+xv_i)h_j)$ at $b$.
A choice of order $k$ gives the scalar $v_i^k$ times the row
$$
     h_j^k g^{(k)}(b h_j)/k!.                                    \tag{2}
$$
Equal orders within the block give equal rows after scaling.
For the smallest possible total order the distinct permitted
orders must therefore be exactly those in the table. Summing
their assignments to the rows gives $\det(v_i^{k})$ with columns
in increasing order. This is $V_b$ by extracting $v_i$ in the
odd case and using the Vandermonde determinant. The latter is
divisible by every $w_j-w_i$, has the degree of their product
and has coefficient one at $\prod_j w_j^{j-1}$. For $z>0$ zeros
in D the sinh determinant needs total order at least $z^2$
in that block, strictly more than $z(z-1)$. Its contribution
to (1) vanishes even when one affine row is identically zero.

The sum of the selected orders is $m$. In A sum $\binom{s}{2}$
over all blocks. Outside A sum it over positive blocks and add
$z^2$ in B or C and $z(z-1)$ in D. Indeed each positive tie
kills one paired factor per pair, each zero tie kills two and
only B and C have individual factors. This count works for
both signs of the original tied entries.

For the exact scalar put $e=\sum_b\binom{s_b}{2}$ over **all**
blocks. Let $R_*$ be the product over pairs in different blocks
of $b_i-b_j$ in A or $b_i^2-b_j^2$ outside A, in the chosen order
$i<j$. Outside A also multiply by
$\prod_{b>0}(2b)^{\binom{s_b}{2}}$ and, in B or C, by
$\prod_{i:b_i>0} b_i$. Include $2^r$ once more in B. The leading
coefficient of the reordered coroot product is
$(-1)^e R_*\prod_b V_b$. This follows by taking the linear
difference in each tied pair, its sum $2b$ at a positive tie,
and the difference of squares at zero. Thus in (1) replace
the alternant divided by $R(0)$ by the displayed determinant
expression with rows (2) in block order, multiplied by
$(-1)^e/R_*$. Keep the factors $2^r$ or $2^{r-1}$ in that
expression. All cancelled factors are nonzero. At a zero in D
only $T$ survives, so the arbitrary sign there does not matter.
Without zeros a single reversal changes the relative sign and
does not rescale the two terms independently.

## I184. One monomial in the dilation variables

Use a half-integral parameter and the Cartan dimension $r>0$.
In the determinant expression of I183 write $q_j=e^{h_j/2}$.
Apply the substitution of [I186](inserted-trace.md) **after** (2).
Thus translate only polynomial occurrences of $h_j$ by $a_j$,
multiply $q_j$ by $\xi_j$, then put $h_j=t u_j$. There is no
translation of an exponent by $a_j$. Each $\xi_j=s_j$ with
$s_j\in\{1,-1\}$, except in M where $\xi_j=i s_j$ for every
$j$. All are root-trivial since the doubled root exponents in
M are $(2,\pm2)$ on a pair or $4$ on one entry. Here M uses
the symplectic Lie algebra.

Call a row odd if $2b$ is odd. Assign columns arbitrarily to
rows and remember only their oddness and order $k$ from (2).
Project onto the product of $s_j$ over the assigned odd columns
by multiplying by that product and averaging over signs. A
permutation contributes only if it preserves the odd allocation,
since averaging a single unpaired sign gives zero. Also extract
$\prod_j a_j^{k_j}$ where $k_j$ is the assigned order. The
total degree requested equals the sum of all row orders.
Every row must now use its top translation power, so each
column receives its assigned order. This argument works even
when several $k_j$ are zero. Permute the rows and columns once
to group them by oddness and order. The surviving sum is the
product of the determinants in these groups, with a common sign.

In A the remaining entry, up to its row constant, is
$e^{t b u_j}$. In the skew cases consider first the unique
determinant in B and C or the cosh determinant in D. Write
$p=(\sigma+k)\bmod2$ with $\sigma=1$ for B and C, $\sigma=0$
for D. In M use $\sigma=1$ for even rows and $0$ for odd rows.
Indeed the odd rows have $i^{-2b}=-i^{2b}$, which interchanges
sinh and cosh. The even rows have equal factors. The
resulting entry is cosh if $p=0$ and sinh if $p=1$, with
argument $t b u_j$. Each zero row has $p=0$. All omitted
factors are nonzero row constants, including the factorials
in (2).

Within a group of size $d$, order the columns and prescribe
exponents $\ell_j$ in that order. In A take $0,\ldots,d-1$.
Elsewhere take $p,p+2,\ldots,p+2d-2$. Put $D=\sum_j\ell_j$
over all columns. Extract $t^D\prod_j u_j^{\ell_j}$ after the
preceding two extractions. The contribution of this group is
exactly
$$
 \det(b_i^{\ell_j})_{i,j}\big/\prod_j\ell_j!
$$
up to the stated constants. Indeed each column has its own
variable and takes precisely one power, contributing equally
to the $t$-degree. The determinant is a Vandermonde in the
signed values in A and in the squares elsewhere, with an
additional $\prod_i b_i$ when $p=1$. Within one group the
values are distinct by the row orders, and no zero is used
when $p=1$. In particular $0^0=1$ causes no exception.
In D without zeros the second determinant has the other
parity in every assigned column and contributes zero.
The exhibited coefficient works for both relative signs.

Thus the projected coefficient is nonzero. The contribution
to $D$ of each group is $\binom d2$ in A and $d(d-1+p)$ in
the skew cases. We have extracted a single monomial and
need no assertion about which earlier coefficients vanish.

## I185. A bounded choice for all equations

Let $K$ be the largest row order in I183 or zero for an empty
list. The unprojected numerator after specialization admits
a **single** choice
$$
    s_j\in\{-1,1\},\qquad a_j\in\{0,1,\ldots,K\}
$$
for which its coefficient of $t^D$ is nonzero as a polynomial
in the independent $u_j$. Indeed extract the prescribed
$u$-monomial of I184 at that degree. Its sign projection has
a nonzero translation coefficient, so for some signs it is a
nonzero polynomial in the $a_j$. Each such variable occurs
in only one column in a determinant term. Its degree is at
most $K$. A polynomial of these separate degrees vanishing
on the displayed grid vanishes identically by applying the
one-variable root bound in each variable. This proves the
choice without any search. For rank zero take $D=K=0$, the
empty choice and numerator one.

The denominator is $e^\rho\prod_{\alpha>0}(1-e^{-\alpha})$
by Z3. Root-triviality gives its coefficient of lowest degree
as $\xi^{2\rho}\prod_{\alpha>0}\alpha(u)$ at degree $N$,
the number of positive roots. This is nonzero in the polynomial
ring. Hence the quotient has order at most $D-N$ in the
Laurent field with rational coefficients in $u$. Products
use disjoint variables and the orders add. In particular a
diagonal scalar shift in type A has not been discarded, and
the two components at an even orthogonal central value require
no average. By [I187](inserted-trace.md) this choice preserves the
vanishing of **all** ideal words. Use the actual order,
which can be smaller, when taking their leading symbols. The identification
$D=N-\dim\mathcal O/2$ for the required lists is the separate
column calculation in [L2–4](../ac/order.md).
