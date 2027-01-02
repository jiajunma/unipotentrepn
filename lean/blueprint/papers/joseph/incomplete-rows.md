# Central fibres for incomplete sets of supported rows

[Counting v4 (3.19) #877](https://github.com/jiajunma/unipotentrepn/issues/877) ·
[The central column](projected-degree.md) ·
[The original domain](supported-quotient.md) ·
[The two actions](verma-translations.md)

## Restrict to the actual image

Let $G$ be finite and $A=\mathbf C[G]$. Let $S$ on $Z$ be
finite-dimensional and simple and $P$ on $V$ an arbitrary
representation. Write $S(r),P(r)$ also for the corresponding
actions of $r\in A$. Keep an intertwining inclusion $i:Z\to V$
with left inverse $p$ and a linear surjection $q:V\to U$ with
section $f$. The latter three linear maps need not intertwine.
For the given $c_j\in A$ assume only
$$
               P(c_j)x=\ell_j(qx)i(v_j)
              \quad\hbox{for every }j,x .                    \tag{N20}
$$
Set $W=\sum_j A c_j$ and $T(w)=pP(w)f$. The formula for $W$
agrees with the original sum of left spans by the range of
right multiplication by $c_j$. In particular $aw\in W$
for $a\in A$. To see this inside the sum of subspaces,
the condition $aw\in W$ is linear in $w$ and holds on
each $A c_j$ by $a(rc_j)=(ar)c_j$.

From the factorization on the whole of $V$ and the
[central calculation](projected-degree.md) before using row
reconstruction,
$$
       P(w)=iT(w)q,\qquad ew=\mathcal L(T(w)qi),\qquad
                       e=\mathcal L(1_Z).
$$
Since $S(e)=1_Z$ and $P(e)i=iS(e)$, the image of $i$ is
fixed pointwise by $P(e)$. It follows that
$$
              P(ew)=P(e)P(w)=P(w),\qquad T(ew)=T(w).          \tag{N21}
$$
For $w,y\in W$, equality of central values gives equality
of ambient operators by (N21). Equal ambient operators have
the same restriction by composition with $p,f$. Equal
restrictions give equal central values by the lift formula.
Taking one element zero gives the kernel criterion. Equivalently
the lift $T\mapsto\mathcal L(Tqi)$ is a section on the actual
image of $T$. None of these equalities uses a nonzero row,
a reconstruction of $U$, or finiteness of the list.

## The projection on the strict quotient

Multiplication by $e$ defines a linear endomorphism $E$ of $W$.
Indeed it is the restriction of the linear map $w\mapsto ew$
with codomain narrowed by left stability. By $e^2=e$ it satisfies
$E^2=E$. For a linear subspace $D\subseteq W$ with $P(D)=0$,
the kernel criterion gives $D\subseteq\ker E$. Hence $E$ descends
to a linear map $F:W/D\to W$ with $F([w])=Ew$. Composing with the
quotient map gives $Q:W/D\to W/D$,
$$
             Q([w])=[Ew],\qquad Q^2=Q .                       \tag{N22}
$$
For the second equality take a representative and apply the first
formula twice. Applying $F$ to $[Ew]=[Ey]$ recovers $Ew=Ey$,
so the quotient is injective on the image of $E$. In particular
$Q([w])=0$ exactly when $P(w)=0$, and
$$
         \ker Q = \{[w-Ew]:w\in W\}.
$$
Each displayed difference is killed by idempotence. Conversely
if $[w]$ lies in the kernel then $Ew=0$, and the difference gives
the class back. This is the image of $(1-e)W$ in $W/D$. The
argument covers the zero subspace and a strict space equal to the
entire annihilator. No right stability or ideal property of $D$
is needed for (N22).

## The test on functions

When $V$ is the homogeneous power space in degree $d$, its power
test is injective on all endomorphisms, by spanning and pointwise
evaluation. Thus equality of the two full power tests of $P(w)$
and $P(y)$ is equivalent to $ew=ey$ and to $Q([w])=Q([y])$.
This includes $d=0$, $U=0$, a list with no active rows, repeated
rows and an empty list. Apply this equivalence to the Verma
elements in the [translation formulas](verma-translations.md).
Determining the actual basal rows, proving strict vanishing in
the cell model and identifying the special constituent remain in
[#721](https://github.com/jiajunma/unipotentrepn/issues/721).

The [rank-one criterion](rank-column.md) proves simplicity and multiplicity one directly from a nonzero rank-one operator on the full space.
