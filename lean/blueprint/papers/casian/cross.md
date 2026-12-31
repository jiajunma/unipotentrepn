# The cross action from nilradical indices

[Counting v4, Theorem 4.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=30) · [#735](https://github.com/jiajunma/unipotentrepn/issues/735) · [Flag coordinates](coordinates.md) · [Borel changes](borels.md)

We compute the representation itself. This gives a basis of
coherent classes indexed by (4.3), with an explicit filtration
for the sign computation. The construction uses neither values
of characters on regular real group elements nor a realization
of any pair by a smooth representation.

## W1. The coordinate of a family

At a flag $y$ as in L1 put $B_y(X)=\sum_i(-1)^i[H_i(\mathfrak n_y,X)]$.
For a pair in the generalized $q$ block its differentials on the
whole Cartan belong to
$$
                        \xi(Wq+\rho).                             \tag{20}
$$
Indeed use the central projection on coinvariants of B2 with the
whole nilradical. This is the Harish-Chandra polynomial with
positive root letters ordered first. Its scalar at $d$ is
$\chi_{\xi^{-1}d-\rho}$ by the highest weight calculation in
the opposite chamber. The same equality on homology was proved
by free resolutions in B2. Apply the central character criterion
and use finiteness P5. The compact part of the action on the
index is always retained.

For every coherent family $\Psi$ and regular $q\in\Lambda$, take
the coefficient at differential $\xi(q+\rho)$ of $B_y(\Psi(q))$
and read its $T$-types by L1. Write $b_\gamma(\Psi)$ for the
coefficient of $\sigma$ corresponding to $\gamma=(H,\xi,\Gamma)$.
This is independent of $q$. To verify this, first note that the
family $B_y\Psi$ is coherent with respect to restricted tensors.
Use a Borel weight filtration of the finite tensor and take the
homology index. Its weights are actual characters on $H$ through
$\iota$, and the filtration is $H$-stable since its image is
in the diagonal group. Each line twists the index by its
character.

For each $w\in W$ and each irreducible Cartan type at differential
$\xi(wq+\rho)$ form the single-type family with increments
$\xi(w\beta)$ when the argument increases by $\beta\in Q_\iota$.
These families obey the same tensor equations by Weyl invariance
of the weight multiset. They form a basis for the coherent
families subject to (20). Indeed at a regular $q$ they give exactly
the basis there, with no repetitions. The evaluation injectivity
argument of [W4](../joseph/weights.md#w4-evaluation-and-both-actions)
only uses the equations for distinct-orbit sums of weights and
the direct decomposition by infinitesimal characters. These
apply here, grading a differential $d$ by the orbit of
$\xi^{-1}d-\rho$. More explicitly, from zero at a regular $q$
use the orbit sum of $\eta-q$ and project to the orbit of $\eta$
for generic $\eta$ in the coset. A shift $u(\eta-q)$ contributing
would give $q+u(\eta-q)=v\eta$. Outside finitely many proper
affine subspaces of the semisimple variables this forces $u=v$
and $u q=q$, hence $u=1$. From such $\eta$ use the orbit sum
of $z-\eta$ for any fixed $z$ and project to $Wz$. The equation
$\eta+u(z-\eta)=v z$ forces $u=1$ for generic $\eta$, giving
just the shift $z-\eta$ once. The root lattice avoids a finite
union of proper affine conditions, by the polynomial test on
its integer grid. This also works in rank zero. The claimed
basis and independence follow. This argument gives coefficients
at other $w$ as well, even when $w$ does not preserve the coset.

## W2. The two rank-one indices

The real-root comparison is the step in which components of $T$
can act differently on the two exponents. Let $\alpha$ be a
simple **real** root at $y$. Use $e,f,h=\alpha^\vee$ with
$[e,f]=h$ and $f=-\theta e$ as in B1. Put
$$
 k=e-f,\quad D=-i k,\quad
 X=(-h-i(e+f))/2,\quad Y=(-h+i(e+f))/2 .
$$
The brackets give $[D,X]=2X,\ [D,Y]=-2Y,\ [X,Y]=D$ and
$$
         E=D+X-Y=-2ie,\qquad h=-X-Y,\qquad [h,E]=2E .
$$
Write $\mathfrak z=\ker(\alpha|\mathfrak h)$ and
$\mathfrak u$ for the sum of the other positive root spaces.
The Levi is $\mathfrak z+\mathfrak{sl}_2$. Its compact replacement
has Cartan $\mathfrak z+\mathbf C D$ and positive nilradical
$\mathfrak u+\mathbf C X$. Indeed the displayed triple is
obtained from the old triple by an inner change in the rank-one
algebra, which preserves $\mathfrak u$. The new Cartan is real
and stable for $\theta$, with one fewer split direction because
$k$ is real compact. For the change of triple one can diagonalize
$D$ on the two-dimensional module with eigenvalues $1,-1$ and
normalize an eigenbasis by $X,Y$.

On $T$ put $a=\alpha|_T$, $T_+=\ker a$,
$m=\exp(\pi k/2)$ and $r=m^2$. Since $T$ commutes with
$\theta$ in the adjoint action, $a$ takes values in $\{1,-1\}$.
An element with value $-1$ negates $D$ and exchanges $X,Y$.
The group $T_+$ fixes the triple pointwise and belongs to the
compact part of the replacement Cartan. The element $m$
represents the real reflection and $r\in T_+$, with trivial
adjoint action on the triple. We keep the action of $r$ even
when the compact torus covers its adjoint image.

For any input pair $V$ set $Z_i=H_i(\mathfrak u,V)$. Use B2
to split each $Z_i$ by the finitely many simultaneous primary
labels of $\mathfrak z$ and of
$$
       \Omega=(D-1)^2+4XY=(h-1)^2+4ef .
$$
The identity follows by substitution, and this element commutes
with the Levi. On each summand $Z$ the differentials for the
last exterior letter in the two indices are $E$ and $X$.
Both have finite kernel and cokernel, by B3 and P5 at the
two flags. The corresponding two-column calculation respects
the primary splitting. In a Cartan test with last letter $E$,
the action of $h$ on the target is $h$ and on the source is
$h+2$. On the quotient and on the kernel, respectively, $\Omega$
is $(h_{\rm test}-1)^2$. For the kernel use
$\Omega=(h+1)^2+4fe$. The identical assertion holds with
$X,D$ at the compact replacement. The actions of $\mathfrak z$
are unchanged. Thus one can recover the primary parts of the
index by grouping its differentials. In particular vanishing
of the compact replacement index implies vanishing for each
primary label, also after restriction to $T_+$ and the compact
circle generated by $k$.

## W3. Why a finite window computes both traces

The circle acts locally finitely on $Z$ because it preserves
$\mathfrak u$ and acts on the original exterior chains. It
is a circle since a full rotation acts centrally in the
connected derived group by the root strings and that group
has finite center in Harish-Chandra's class. Thus
$Z=\bigoplus_j V_j$ for the $D$-weights $j$ in a fixed
$\frac1b\mathbf Z$, with $b$ a positive integer. On $V_j$
the operator $4YX$ is $\Omega-(j+1)^2$ and $4XY$ is
$\Omega-(j-1)^2$. Outside finitely many weights $X,Y$
are isomorphisms between neighboring spaces where they
act in opposite directions. This follows by inverting the
scalar plus nilpotent compositions on both spaces.

For $R$ large truncate the $E$ complex to
$$
    a\otimes\bigoplus_{|j|\le R-2}V_j
         \ \xrightarrow{\ E\ }\ \bigoplus_{|j|\le R}V_j .        \tag{21}
$$
It has the same kernel and cokernel as the full complex.
Eliminate the highest term above $R$ by $X$ from two places
lower, and the lowest below $-R$ by $-Y$ from two places
higher. These operations terminate and do not cross the
opposite cutoff. Conversely any input outside the window
on the left has an extreme image outside the right window,
by injectivity of the outer steps. This proves both assertions
without assuming finite weight multiplicities.

In fact all $V_j$ are finite. In one arithmetic progression
modulo $2$ project the target of (21) away from its bottom
two weights, inserting zero spaces where necessary. Pair
the input at weight $j$ with the output at $j+2$. The
projected matrix is triangular with diagonal $X$, whose
individual kernels and cokernels are finite by W2. Thus its
kernel is finite by successively solving from the top. Its
unprojected cokernel is finite by (21), so the two discarded
spaces are finite. Indeed their sum modulo the image of this
finite kernel injects into the unprojected cokernel. Each
next space is finite by the finite cokernel of $X$. This
argument applies to all the finitely many progressions and
arbitrarily large $R$.

The $T$-action respects (21). The $h$ action on its homology
can also be computed within the window. Let $C$ on $V_j$
be multiplication by $c_j=\operatorname{sign}(j)$ with
$c_0=0$, viewed as a map to the twisted source in the full
complex, so it is $T$-equivariant. The endomorphisms
$$
            H_0=h+E C,\qquad H_1=h+2+C E                        \tag{22}
$$
on target and source induce the original action since we
added a chain homotopy. They preserve their respective
windows. At an upper end the coefficient of $X$ is $-1+1=0$
and at a lower end that of $Y$ is $-1-(-1)=0$. Take the
cutoff large enough that both the weight and its outward
neighbor have the indicated sign. The identity
$H_0 E=E H_1$ gives the claim. In particular the trace of
$t(h_{\rm test}-1)$ on the index is the trace difference
of $t(H_0-1)$ and $t(H_1-1)$ on these two finite spaces.

## W4. The reflection comparison with every component

Work with the signed sum over $i$ and any virtual finite input
in a regular block. Fix a primary label as above. If the square
parameter of $\Omega$ is zero, the real index for this label
is already zero by (20), since $h_{\rm test}$ would have value
one. Otherwise write it $\lambda^2$ and denote the two real
index coefficients as virtual $T$-modules at $h_{\rm test}$
values $1+\lambda,1-\lambda$ by $F_+,F_-$. Take the same
$\mathfrak z$ differential on both. We prove
$$
       F_-={}^{m}F_+,\qquad
       ({}^{m}F)(t)=F(m^{-1}tm),                                 \tag{23}
$$
provided the compact replacement index is zero. All traces
below are taken with the signs and virtual coefficients just
specified. Write $\tau_j$ for the virtual $T_+$-character on
$V_j$ and take a common sufficiently large window.

For $t\in T_+$ the compact index at weight $j$ is
$\tau_j(t)-\tau_{j-2}(t)$ by taking the finite index of $X$.
Here $T_+$ acts trivially on the exterior letter. Hence the
$\tau_j$ are constant along each progression. Now in (22) the
diagonal parts of $H_0-1,H_1-1$ at $j$ are $|j|-1, |j|+1$.
The difference of traces with $t$ is zero. Indeed in the
interval from bottom $l$ to top $u$ in a progression the
two end contributions sum to $u-l-2$, and the interior
contributes $-2$ times $(u-l)/2-1$, all with the same
$\tau_j(t)$. Thus $\lambda(F_+(t)-F_-(t))=0$. Since $m$
commutes with $T_+$, this gives (23) there.

For $t$ outside $T_+$, conjugation by $m^{-1}$ replaces $t$
by $t r$, because $t$ inverts the circle. In the ordinary
trace of $t$ on (21) only weight zero contributes, so
$F_++F_-$ has the same value at $t$ and $t r$. For the
trace of $t(h_{\rm test}-1)$ the two diagonal contributions
at weight zero cancel. On the target the scalar is $-1$
and on the source it is $1$ times the exterior sign $-1$.
The only remaining traces involve weights $1,-1$, since the
other terms shift by two and $t$ reverses weights. On both
these weights $r$ acts by $-1$, including on the twisted
source. Therefore $\lambda(F_+-F_-)$ has opposite values
at $t$ and $t r$. Adding and subtracting gives (23) here
as well. Character orthogonality for the full compact group
gives equality of classes. No central or component character
has been divided out.

The two exponents are the reflected ones because $\xi\rho(h)=1$
and reflection fixes $\mathfrak z$. Conjugating the Borel by $m$
gives the adjacent Borel $y'$ and transports the exterior
complex. On $T$ the induced conjugation has square the identity
on characters, since $m^2\in T$. Thus (23) compares the index
at $y$ at a reflected parameter with the index at $y'$ at
the unreflected one, with sign $+1$ and no extra twist.

## W5. Injectivity with a single exponent

For a real Cartan use its split dimension, including any split
center. Write $B_y[u]$ for the part at differential
$\xi(u+\rho)$, recorded on the actual $T$. For any virtual input
in a regular block suppose all the full indices for smaller split
dimension vanish. For a simple abstract reflection $s$, put
$y'=(H,\xi s)$ and let $\alpha$ be the corresponding positive
root in $\mathfrak h^*$. Then
$$
      B_y[s u]=
      \begin{cases}
          B_{y'}[u] & \alpha\text{ real},\\
          -\,(\alpha|_T)\otimes B_{y'}[u]&\alpha\text{ nonreal}.
      \end{cases}                                               \tag{24}
$$
Here $u$ may be any point of the Weyl orbit of the parameter.
In the first case the compact replacement has smaller split
dimension and W4 applies. In the second use (B2) of B3, since
$\xi s(u+\rho)=\xi(su+\rho)-\alpha$. This use of (24) imposes
no lattice restriction on the intermediate orbit points.

If all the $b_\gamma$ on a family vanish up to and including
a given split dimension, all the $B_y$ there vanish on its
value at any regular $q$. Indeed proceed in increasing split
dimension. At the current dimension W1 gives $B_y[q]=0$ for
every flag, using transport in L1. By induction all the terms
at smaller split dimension already vanish, so apply (24) along
a word for any $w\in W$. The value at $w q$ in this notation
is reduced to the single exponent $q$ at the last flag. This
proves the assertion by (20), starting with no smaller terms.
In particular vanishing of all $b_\gamma$ gives zero by the
[flag detection proof](detection.md#d5-the-global-multiplier)
and regular evaluation C-4.1.

Together with (19) this makes
$$
            b:\operatorname{Coh}_\Lambda K(G)\ \xrightarrow{\sim}\
                   \mathbf C^{\mathcal P_\Lambda(G)}
$$
an isomorphism of vector spaces. In particular there is a
unique basis $S_\gamma$ with $b_\delta(S_\gamma)=
\mathbf1_{\delta=\gamma}$. This constructs the basis needed
for the sign argument on the actual parameter set by inverting
finite indices. No identification of $S_\gamma$ with a
particular submodule or a Langlands quotient is required for
the representation identity in 4.5.

## W6. The triangular action

Take the decreasing filtration $F_d$ of families whose coordinates
of split dimension less than $d$ vanish. Keep a regular $q$
and let $w\in W_\Lambda$, the **full** stabilizer of the coset.
Evaluate $w\Psi$ at $q$, so the input is $\Psi(w^{-1}q)$.
Since $w^{-1}q$ belongs to the same coset, the induction of W5
proves first that $F_d$ is invariant. At split dimension $d$
one can apply (24) to compare $B_y[q]$ of this input with
$B_{(H,\xi w)}[w^{-1}q]$ of the same input.

Here is the type bookkeeping along the word. Keep the normalized
argument in $\mathfrak h^*$ fixed as the chamber changes. For a
nonreal step, the coefficient wanted on the next flag has type
$\sigma'=\sigma\otimes(-\alpha|_T)$, by (24). For a real step
it has type $\sigma'=\sigma$. In L1 the character $p_y$ changes
by the following amounts.
For a complex root it changes by $-\alpha|_T$. Indeed a positive
pair leaves or a positive pair of negatives enters, and the two
restrictions in a pair agree. For a compact imaginary root the
change is $-2\alpha|_T$, and for a noncompact imaginary root it
is zero. For a real step it is zero. In these cases the changes
of $\delta$ in (4.2) are respectively $0,\alpha,-\alpha,0$.
It follows in all cases that undoing $p_y$ changes the Cartan
type by exactly $\delta(\xi s)-\delta(\xi)$ as an actual root
character. The split differential also agrees, since the
normalized argument is fixed. This calculation does not presume
an intermediate map of the original coset to itself.

Consequently after the full word the parameter at $w^{-1}q$ is
$$
            \Gamma_q\otimes(\delta(\xi w)-\delta(\xi)).
$$
By the increment rule this is exactly the value there of
$w^{-1}\times\gamma$ in (4.5), whose flag is $(H,\xi w)$.
The remaining scalar is $-1$ for each nonreal crossing. Its
product $\varepsilon(\xi,w)$ is the parity sign of the number
of nonreal root lines on which the positive choice changes
between the two chambers. Indeed each simple step changes just
one line. This shows independence of the word. Thus on $F_d$
at dimension $d$,
$$
         b_\gamma(w\Psi)=
             \varepsilon(\xi,w)b_{w^{-1}\times\gamma}(\Psi).
                                                                    \tag{25}
$$
Equivalently each $w S_\gamma$ has the specified signed
leading basis vector, with possible corrections only at strictly
larger split dimension. There is no need to express $w$ by
reflections in $W(\Lambda)$.

## W7. The sign on an orbit

If $w$ stabilizes the class $\gamma$, its action on the Cartan
via $\xi w\xi^{-1}$ is a real Weyl element. It has a compact
representative by F3 and commutes with $\theta$ on roots.
For complex root lines group the lines in two-element
$\theta$-orbits. Mark such an orbit when the two positive
choices are interchanged up to a negative sign by $\theta$.
The mark switches precisely when the number of changed lines
in the orbit is odd. A real Weyl element permutes the orbits
and preserves the total number of marks when transporting the
positive system. Thus the total number of complex changes is
even. The remaining sign in (25) counts imaginary changes.

On the Weyl stabilizer of $\mathfrak t$ the parity of imaginary
changes is a character, since composing signed permutations of
the imaginary root lines multiplies their products of signs.
It is trivial on the subgroup preserving a positive system
there. It is the sign on the imaginary Weyl group, since a
simple imaginary reflection for that system reverses one
positive choice and permutes the others. These determine the
character, as one can bring any such positive system to the
original one by the imaginary reflection group. Hence (25)
gives precisely (4.6), independent of the choices and also
valid for the empty imaginary system.

On a cross orbit in $F_d/F_{d+1}$ send the translate of the
generating line of $\operatorname{Ind}_{W_\gamma}^{W_\Lambda}
\operatorname{sgn}_\gamma$ to the same translate of the class
of $S_\gamma$. The stabilizer calculation makes this well
defined and the distinct cosets give the distinct basis lines
by (25). The resulting maps together are an isomorphism.
Averaging a projection over the finite group splits each step
of the filtration over $\mathbf C$. We obtain
$$
           \operatorname{Coh}_\Lambda K(G)
              \ \simeq\!
           \bigoplus_{\gamma\in W_\Lambda\backslash\mathcal P_\Lambda(G)}
             \operatorname{Ind}_{W_\gamma}^{W_\Lambda}
                          \operatorname{sgn}_\gamma .
$$
This proves C-4.5. A finite central subgroup acting trivially
on the specified tensors acts trivially on flags and their
root spaces. Its operators pass unchanged through the point
tests, the split comparison, and the correction $p_y$.
Consequently $b$ identifies a prescribed central character
with exactly the parameters having that character. This can
also be seen directly by applying the central idempotent to
each exterior chain. Thus the same formula holds on the
specified genuine part. For restriction to any subgroup of
$W_\Lambda$ simply take its own orbits in (25), with the
restricted stabilizer signs.
