# All real flags for the induction in Appendix A.2

[JAMS pp. 93–97](https://doi.org/10.1090/jams/1082) · [Corrections to pp. 67–69](../../../../papers/BMSZ_JAMS_correction.tex#L214) · [Real degree](induction.md) · [#8](https://github.com/jiajunma/unipotentrepn/issues/8) · [#709](https://github.com/jiajunma/unipotentrepn/issues/709)

In this case each intersection in Definition A.1 is a
**single** parabolic orbit. We prove this along with
A.4–7 to justify the passage from the general degree to
the coefficients in the paper. For the matching formal
objects see [the blocks](../../src/chapters/parabolic.tex),
[the real orbits](../../src/chapters/real_induction.tex)
and [the primitive forms](../../src/chapters/primitive.tex).

Use the full real isometry group with complex bilinear
form $B$ of symmetry $\epsilon$, antilinear $J$ with
$J^2=\epsilon\dot\epsilon$ and
$B(Jv,Jw)=\overline{B(v,w)}$. All subspaces and maps
called real below are complex subspaces stable by $J$
and complex linear maps commuting with $J$. Dimensions
are complex. Use $V=E\oplus V_0\oplus E'$ as in (A.2),
$D=B|_{E\times E'}$, $k=\dim E>0$ and the stabilizer $P$
of $E$. The linear Levi entry is zero and the middle
entry $N=X_0$ is a fixed real skew nilpotent. Write
$$
 H_0=\ker N,\quad R_0=H_0\cap\operatorname{im} N,\quad
 u=\dim H_0,\quad k\ge\dim R_0,\qquad d=(u-k)_+ .               \tag{W1}
$$
Use this positive part also in the injective case.
The stabilizer over $N$ is
$H=(\mathrm{GL}(E')_J\times Z_{G_0}(N))\ltimes U$.
A block over $N$ is
$$
 X=\begin{pmatrix}0&A&T\\0&N&S\\0&0&0\end{pmatrix},
 \quad D(Av,w)=-B(v,Sw),\quad
 t(w,z)=D(Tw,z)=-\epsilon\,t(z,w).                              \tag{W2}
$$
The formula follows by pairing the three block columns
and is equivalent to (A.4)–(A.5). Write $L_0$ for any
real complement of $\operatorname{im}N$ in $V_0$.
A form is regular if it is nondegenerate or is alternating
of odd dimension with radical of dimension one. Below the
map $S$ in (W2) is a block. For the orbit subscript of
(M1) write $\mathcal S=\{0\}\times(G_0\cdot N)$.

## W1. Real changes of frame

A real subspace has a real complement by averaging a
projection with its conjugate under $J$. Real bases in
the case $J^2=1$ come from fixed vectors by splitting
real and imaginary parts. For $J^2=-1$ use pairs $v,Jv$,
which are independent for $v\ne0$, and take successive
complements. In particular dimension differences and
all requested ranks between real spaces then have even
complex size.

Let $C$ be a compatible form of symmetry $\delta$ on a
space with $J^2=s$. Write $\alpha(1)=1,\alpha(-1)=i$.
The form $\alpha(\delta s)C(v,Jw)$ is Hermitian, linear
in $v$. The pullback under $J$ is its complex conjugate
times $\delta s$. This follows by applying $J$ twice
and interchanging the two slots of $C$. Relative to an
auxiliary positive Hermitian metric making $J$ antiunitary
(by averaging), its self-adjoint matrix therefore commutes
or anticommutes with $J$ according to this sign. Diagonalize
and rescale the nonzero eigendirections by inverse square
roots of absolute eigenvalues. For sign $+1$ the two
definite spaces have real orthonormal frames of the types
just constructed, using orthogonal complements. For sign
$-1$ they are exchanged, and a positive orthonormal frame
and its $J$ image suffice. Thus inertia and radical dimension
classify, and every allowed pair is realized by these
frames, recovering $C$ from the Hermitian form. In the
exchanged case use $Je_i=f_i,\ Jf_i=s e_i$. In particular
all nonzero ranks allowed by these constructions can be
used without changing the given real structure.

Regular forms fill an open dense set and each regular
congruence class is open. Indeed the above construction
achieves the maximal rank, including dimension zero.
Rank failure is polynomial and a nonzero polynomial
has zero set of empty interior. At maximal rank the two
indices are locally constant by retaining definite
frames of the given sizes. The same assertions hold
for the regular real $d$-planes in a nondegenerate real
space when the sizes are possible. In the commuting
case choose subframes, with pairs in the quaternionic
case. In the exchanged case take whole exchanged pairs,
adjoining a fixed isotropic vector $e_i+f_i$ from an
unused pair for odd size, possible only for $s=1$.
This constructs regular planes. Use all real frames
of the prescribed size as an open set of linear maps
and apply the minor test there to the restricted matrix.
Local graph sections give the Grassmannian topology.

For transitivity at fixed inertia match the nondegenerate
part of the plane in the two spaces. In the odd
alternating case there remains one null line in each
orthogonal complement. Choose a real generator and pair
it to one with a real vector by nondegeneracy, obtaining
an alternating plane. Match these too. The rest of the
ambient forms have the same inertia by orthogonal
subtraction and admit an isometry by the frame argument.
This proves extension and openness of each plane orbit.

## W2. The leading entries and Proposition A.4

Since $H_0^\perp=\operatorname{im}N$ by skewness and
rank, $R_0$ is exactly the radical on $H_0$. The map
$N:\ker N^2\to R_0$ is onto with kernel $H_0$, giving
the dimension in (A.6). The pairing of $L_0$ with
$H_0$ is perfect. Consequently $S\mapsto A|_{H_0}$
is onto the real maps $H_0\to E$, with a linear
section having values $S:E'\to L_0$. Its kernel
consists of $S$ with image in $\operatorname{im}N$.

To see the full action on this quotient, for any real
$C:V_0\to E$ let $R:E'\to V_0$ satisfy
$B(v,Rw)=-D(Cv,w)$. The upper triangular isometry
$$
     \begin{pmatrix}1&C&CR/2\\0&1&R\\0&0&1\end{pmatrix}
$$
is the exponential of the corresponding strictly
upper skew map. Direct multiplication conjugates
the entries by
$$
        A'=A+CN,\qquad S'=S-NR,\qquad T'=T+CS-A'R .            \tag{W3}
$$
The remaining upper corner in the radical commutes with
$X$. Thus in the leading quotient all differences with
the same $A|_{H_0}$ are obtained, by factoring the
difference through $N$ and extending on a real complement.
The diagonal factors act by arbitrary real change in $E$
and centralizer change of source on $H_0$.

The centralizer induces the whole isometry group on
$H_0/R_0$ and arbitrary changes of its section. Indeed
take a real complement $D_0$ to $R_0$ in $H_0$. It is
nondegenerate, killed by $N$, and $D_0^\perp$ is stable
by $N$. Extend an isometry of $D_0$ by identity. For any
real $f:D_0\to R_0$ extend it by zero on $D_0^\perp$
and take $f-f^*$ for the ambient bilinear adjoint.
Both summands commute with $N$ since $Nf=fN=0$.
The adjoint kills $H_0$ by orthogonality to $R_0$,
and on $H_0$ the exponential of the difference acts
by $1+f$. It is a real centralizing isometry. This
realizes every required change of lift.

For $k\ge u$, maximality means injectivity on $H_0$.
This is open dense and gives one orbit by real frame
extension in $E$. For $k<u$, maximality requires
surjectivity there, injectivity on $R_0$ and regularity
of $F=H_0\cap\ker A$. On the first two conditions the
kernel is a graph over a $d$-plane in $H_0/R_0$, with
the restriction of the quotient form. All such planes
and graphs occur by taking an isomorphism $H_0/F\to E$.
They exist since $k\ge\dim R_0$. The first two ranks
are open dense by minors. On their locus the map to
the Grassmannian is open. In a graph chart the plane,
a map from it into $R_0$ and an isomorphism from a
complement to $E$ are free coordinates. W1 now gives
openness and density and openness of every orbit.
Two entries are conjugate exactly when the planes
$V_S$ are, by the two centralizer lifts and change
of frame in $E$. This proves all three assertions
of A.4 including intersection with every slice (A.7).
For a transverse $S$ on this locus,
$\dim F=(u-k)_+$ and $\dim\ker S=(k-u)_+$ by duality.

## W3. The corner and Proposition A.5

Use (W3) to put $S$ in the transverse slice. Write
$L=\ker S$ and fix any real projection $p:E'\to L$.
In a further shear with $CN=0$ we have $NR=0$ by
adjointness. Then the change of the form is
$l(w,z)-\epsilon l(z,w)$ where $l(w,z)=D(CSw,z)$.
Specify
$$
                   l(w,z)=\tfrac12 t(pw-w,z+pz).
$$
This vanishes for $w\in L$, and $\operatorname{im}S$
misses $\operatorname{im}N$, so such $C$ exists by
perfection and extension. Expanding gives the new
corner $t(pw,pz)$. The same argument applied to a
difference permits any change zero on $L\times L$.

For necessity under a general conjugation over $N$,
let the diagonal maps be $f,g,h$ on $E,V_0,E'$ with
$D(fv,hw)=D(v,w)$. For $w\in L$ write $v_w$ for the
middle coordinate of the image of $(0,0,w)$. Comparing
the middle coordinate after applying $X'$ gives
$Nv_w+S'hw=0$. Transversality of $S'$ implies
$hw\in\ker S'$. Using also the inverse gives equality
of the transported kernels. The first coordinate is
$A'v_w+T'hw=fTw$. Pair with $hz$ for $z\in L$ to kill
$A'v_w$, giving $t'(hw,hz)=t(w,z)$. Conversely at
fixed $S$ extend a congruence on $L$ by identity on
the chosen complement. Use its dual inverse on $E$
and identity on $V_0$. This preserves $S$ and $A$.
Apply the difference shear to finish. This proves
A.5(b) and independence of extension in (A.8).

The first shear to the fixed slice can be chosen
linearly in the leading entry by fixing complements
for the factorization through $N$. For each leading
entry it translates the corner by a fixed form, and
the restriction from all corners to forms on $L$ is
onto by a real projection. Over the maximal leading
locus the transverse kernels vary continuously by
the minor charts. Regularity on them therefore cuts
out an open set with dense fibres by W1. Together
with W2 this gives density in the whole space, by
first intersecting any open box in the leading
variables and then in the corner. On the resulting
set both the plane inertia of W2 and the kernel
inertia of the changed corner are locally constant.
Equality of those data suffices for conjugacy.
First match the transverse leading entries by W2,
which preserves the restricted inertia by necessity
above, then use the fixed-entry criterion. That
criterion also shows independence of normalization.
Thus this is exactly the saturation in A.5(a) and
every orbit there is open.

## W4. Passing to top orbits

The complete slice $(G_0 N)+\mathfrak u$ is the bundle
associated to the orbit of $N$ under the middle group,
with fibre (W2). Indeed choose local sections of the
orbit map by its constant rank differential. Under
this identification $P$-orbits correspond to $H$-orbits
in the fixed fibre, since fixing the middle block
requires the middle diagonal entry to centralize $N$.
Openness is equivalent by these local sections.
In particular W3 gives open orbits whose union is
dense and open in the complete slice. Each meets
the full-dimensional set of M3, so it lies in that
set by invariance. Conversely each top $P$-orbit
is open by (M3), meets that dense union and is
therefore one of its orbits. Thus **every** flag of
(M1) over a top point is covered by the preceding
normalization.

Here is the calculation on a normalized block. Denote
the radical of $t|_L$ by $R$ and let $a=\dim R$,
$b_0=\dim\operatorname{rad}F$. Using the compressed
corner, one has
$$
 \begin{split}
   \ker X &= E\oplus F\oplus R,\\
   X^{j+2}&=Q N^j M,\quad Q=(A,N,0)^t,\quad M=(0,N,S),\\
   \ker Q&=F,\qquad \operatorname{im}M=F^\perp .                \tag{W4}
 \end{split}
$$
Indeed $Nv+Sw=0$ forces $v\in H_0$, $w\in L$.
Now $Av$ annihilates $L$ while $Tw$ annihilates
the complement, so they vanish separately.
The powers follow by multiplication and the image
claim by taking perpendiculars. In particular
$\operatorname{rank}X^2=\dim V_0-\dim F-b_0$.
For $j\ge1$, $N^jF^\perp=\operatorname{im}N^j$ since
$F^\perp+H_0=V_0$ by $F\cap R_0=0$. Also $Q$ is
injective on this image. Thus the columns of $X$,
successive drops in power rank, are
$$
 k+d+a,\quad k+b_0-a,\quad \min(k,u)-b_0,\quad
 c_2(N),c_3(N),\ldots .                                         \tag{W5}
$$
Only one of $a,b_0$ can be positive, and each is at
most one. For $k\ge u$ the first is one exactly for
$\epsilon=1$ and $k-u$ odd. For $k<u$ the second
is one exactly for $\epsilon=-1$ and $u-k$ odd.
These tests refer to the bilinear symmetry, including
on the two quaternionic spaces where both are zero.

## W5. The centralizer sees the entire fibre

Set $i=0$ for $k\ge u$ and $i=1$ for $k<u$. Define
$$
 K_i=\ker X\cap\operatorname{im}X^i,\qquad
 C_i(X^iv,X^iw)=B(X^iv,w)\quad(X^iv,X^iw\in K_i).
$$
The expression is well defined since $\ker X^i$
is perpendicular to the image. The form has symmetry
$\epsilon(-1)^i$. The subspace $E$ is contained in
$K_i$ and null for $C_i$. This is immediate for
$i=0$. For $i=1$ use $A(H_0)=E$ to lift elements
of $E$ in the middle summand, which is orthogonal
to $E$. For $i=0$ we have $K_i=E\oplus R$ and for
$i=1$ we have $K_i=E\oplus\operatorname{rad}F$ by
$\operatorname{im}X=(\ker X)^\perp$ and (W4).

Unless $a+b_0=1$, these facts recover $E=K_i$
intrinsically. Otherwise $K_i$ has dimension $k+1$
and $C_i$ is symmetric. It pairs $E$ nontrivially
with the extra direction. For $i=0$ use
$R\subset E'$ and perfection of $D$. For $i=1$ a
nonzero element of $\operatorname{rad}F$ does not
belong to $\operatorname{im}N$, since $F\cap R_0=0$.
Any preimage by $X$ must have a nonzero last
coordinate, which pairs with $E$. Thus $C_i$ has
rank exactly two by the null hyperplane and this
pairing. The radical lies in $E$. It has dimension
$k-1$, and the two null lines of the nondegenerate
symmetric quotient plane give exactly two null
hyperplanes. Indeed any null hyperplane must project
to a space of dimension at most one, so contains
the radical. Here $J^2=1$ because a real line occurs,
and both lines are real since one is and $J$ preserves
the unordered pair.

A real centralizing isometry interchanges the two
hyperplanes. In this split plane choose a real
nonisotropic vector and lift it to $X^it\in K_i$
with $Jt=t$ by averaging. For $i=0$ reflect in $t$.
It commutes with $X$ since $Xt=0$ and the perpendicular
is stable. For $i=1$ negate the nondegenerate alternating
plane spanned by $Xt,t$ and fix its perpendicular.
Indeed $B(Xt,t)\ne0$ and $X^2t=0$, so both summands
are stable. On $K_1$ the map is
$$
          w\longmapsto w-
               2\,B(w,t)Xt/B(Xt,t)
$$
since $B(w,Xt)=0$. In either case the induced map is
reflection in the chosen nonisotropic vector. In a
split symmetric plane such a reflection exchanges
the null lines, since neither eigenspace is null.

For **any** other flag over the same $X$ use W4 to
put its block in the normalized form, and transport
back. Its plane is a null $k$-space in this very
$K_i$, since the definitions of $i,K_i,C_i$ use only
$k,u,X,B$. Conversely the orbit of $E$ under the
centralizer consists of flags over $X$. The preceding
argument exhausts all possibilities and attains them
by actual isometries, including the second in the
exception. Hence each intersection is a single
$P$-orbit by (M4), and
$$
        |F_{\mathcal S}(X)|=[Z_G(X):Z_P(X)]=1+a+b_0 .                      \tag{W6}
$$
A metaplectic cover gives the same equation by full
preimage. The use of the entire orthogonal group in
the reflection case is essential.

## W6. Representatives and Propositions A.6 and A.7

For $k\ge u$, a transverse maximal $S$ is exactly a
surjection to $L_0$, by the perfect pairing with
$H_0$. Such maps exist by W1. Extend any regular
form on $\ker S$ by making a complement radical,
uniquely by bilinearity. W2 and W3 classify the open
$H$-orbits exactly by its congruence class, independently
of the complement. By W4 and W5 passing to full
$G$-orbits identifies no two of these orbits and
reaches every induced one. Equation (W6) gives two
precisely for $\epsilon=1$ and $\dim\ker S$ odd, as
in (A.9).

For $k<u$ take a regular real $d$-plane in $H_0/R_0$,
lift it to $A_1$ and complete to
$H_0=R_0\oplus A_1\oplus A_2$ over $J$. Since
$V_0=L_0^\perp\oplus H_0$, prescribe $-A$ zero
on $L_0^\perp\oplus A_1$ and any real isomorphism
on $R_0\oplus A_2$ to $E$. The latter domain has
dimension $k$. This gives exactly all (A.11)
by duality. Every such $S$ takes values in $L_0$,
is injective and is maximal. Its corner is equivalent
to zero by W3. By W2 the leading equivalence is
exactly conjugacy of the original planes. W4 and W5
therefore give the asserted bijection independently
of all these choices, and (W6) gives two exactly
for $\epsilon=-1$ and $d$ odd. This proves A.7.

## W7. The real signs and the compact signs

We describe the orbits in the coordinates of (9.8).
For a real skew nilpotent $X$ write $A_{n+1}(X)$
for the two inertia indices on $\ker X^{n+1}$ of
$$
 Q_n^X(v,w)=(-1)^{\lfloor n/2\rfloor}
        \alpha(\dot\epsilon(-1)^n) B(X^n v,Jw).
                                                                  \tag{W7}
$$
These are Hermitian by W1. Take a real triple by L1
and use its complex finite-dimensional strings.
For clarity, in an irreducible string a highest
weight vector of weight $n$ and its successive
lowerings have raising coefficients $j(n-j+1)$
in the unscaled lowering basis, by the brackets.
Termination gives $n\ge0$ integral and the string
is the symmetric power of the standard two-space.
Complete reducibility follows by compact form
averaging as in the finite module argument. Thus on
$V$ the summands are $D_{n+1}\otimes\mathrm{St}_{n+1}$
with $D_{n+1}$ the spaces of intertwining maps.
The zero element uses trivial strings only.

The standard two-space has real structure conjugation,
$L$ with rows $(0,1),(-1,0)$, and alternating form
with the same matrix, giving positive $B(Lv,Jv)$.
On the $n$-th symmetric power restrict its tensor
form and multiply both the form and the operator
by $(-1)^{\lfloor n/2\rfloor}$ relative to the
tensor powers. The positive metric is then the
restricted tensor metric. Invariance is immediate
on tensors. Any invariant pairing on two strings
is a homomorphism to the dual, hence zero on different
lengths and a scalar multiple of this pairing on
equal lengths, by the highest line and the lowering
basis. Thus the fourth condition of (9.1) gives uniqueness
up to positive scalar. It is required since multiplication
by $i$ would preserve the first three conditions.
We also obtain the orthogonal splitting of $B$ into tensor products. The induced real
structure on the multiplicity space sends an
intertwiner $f$ to $J f J_{\rm St}^{-1}$, because
the triple is real. Its square is $J^2$ and the
bilinear symmetry there is $\epsilon(-1)^n$.

On a shorter summand the $n$-th power is zero.
On a longer string the image by $X^n$ of the kernel
in question is zero or in the highest line, which
pairs only with the lowest line outside that kernel.
On length $n+1$ only the lowest generator
$z=e_2^n$ contributes and $X^nz=n!e_1^n$. Since
$L_{\rm St}z=(-1)^{\lfloor n/2\rfloor}e_1^n$,
(W7) on these generators is the Hermitian form of
W1 on the multiplicity space times
$n!\,B_{\rm St}(L_{\rm St}z,J_{\rm St}z)>0$.
This proves the real classification. The indices
classify each multiplicity space by W1, and matching
them gives an isometry intertwining $J$ and $X$.
Conversely an intertwiner preserves (W7).

To compare with (9.5), on a multiplicity space take
$L_D$ equal to $\alpha(\dot\epsilon(-1)^n)$ times
the sign operator of the Hermitian form in the
normalized frames of W1. It commutes with $J_D$
since in the exchanged case conjugation of $i$ and
interchange of the signs compensate. It preserves
the bilinear form and gives the required positive
metric. The tensor $L_D\otimes L_{\rm St}$ therefore
implements negative transpose on the triple. On
the ambient space this compact structure can be
identified with the specified one by a real isometry.
In fact diagonalize $L/\alpha(\dot\epsilon)$, which
is self-adjoint for the ambient signature form
$\alpha(\dot\epsilon) B(v,Jw)$ and is its sign
operator by positivity. The frames of W1 on its
definite spaces match any two choices. This also
shows uniqueness up to the actual compact group
when the compatible triple is specified by its
multiplicity forms and operators.

The standard string signature is
$(\lceil(n+1)/2\rceil,\lfloor(n+1)/2\rfloor)$,
by the eigenvalues $i,-i$ on the standard two-space
and the displayed tensor sign. Tensoring gives the
alternating signature count (9.9). At each length
the compact matrix of (9.2) has bottom at
$(e_1+i e_2)^n$, with $L_{\rm St}$ eigenvalue
$(-1)^{\lfloor n/2\rfloor}i^n$, equal to one or
$i$ according to parity. Thus on the lengths with
free signs the bottom indices are exactly (W7).
On the others both indices must be equal by W1
and [D1](../ac/signed.md#d1-the-sign-convention).
Conversely all the permitted pairs in D1 occur by
the frames of W1 and these tensor products. Their
signature fixes the ambient real and compact spaces
as above. For (9.3) the same argument without $J,L$
uses complex symmetric or alternating forms on the
multiplicity spaces, unique at the allowed sizes
by diagonal or paired elimination. For (9.5) a
compatible homomorphism has these tensor structures
by division by the standard operators on the
intertwiner spaces. The matching of the definite
frames therefore gives compact conjugacy. Under
(A.1) with the trace pairing the imaginary raising
element in (9.2) is $iX$. This proves the orbit
bijection in the stated conventions, without a
claim about characteristic cycles of representations.

## W8. The signed answer on these flags

In (W4) the maps satisfy $B(Qv,w)=-B(v,Mw)$, by
skewness and the pairing of $A,S$. For $n\ge0$,
$$
 Q_{n+2}^X(x,y)=Q_n^N(Mx,My),\qquad
 X^{n+3}x=0\ \Longleftrightarrow\ N^{n+1}Mx=0,                 \tag{W8}
$$
by (W4), since $F\cap\operatorname{im}N=0$ and the
scalar in (W7) changes sign. For $n\ge1$ the map
$M$ covers the old kernel modulo $H_0$ by W4.
This last space lies in the radical of $Q_n^N$.
Thus all old lengths at least two are lengthened
by two with their signs unchanged. For $n=0$ the
length-three pair is the inertia on
$H_0\cap F^\perp$, equivalently on the orthogonal
complement of $V_S$ in $H_0/R_0$.

For $k\ge u$ all old length-one rows are therefore
lengthened to three. The new length-one pair is
zero unless $a=1$, when it is $(1,1)$ by the split
plane in W5. The new length-two pair is exactly
the inertia of $\alpha(-\dot\epsilon)t(w,Jz)$ on
$L$. Indeed lift the corner to vectors in $E'$
from $L$. They are killed by $X^2$ and
$Q_1^X$ restricts to that form. Its rank
$k-u-a$ is the entire number of length-two
rows by (W5), so both indices agree. Thus with
$\delta_0=k-u\ge0$ the pair of size $\delta_0-a$
is balanced for $B,D,C^*$, arbitrary for $C$
and its cover, and has both entries even for
$D^*$. Every listed pair occurs exactly once
by W1 and W6.

For $k<u$ put $A=V_S$. In length one (W7)
on $\ker X=E\oplus F$ gives exactly the pair
on $A$. For $b_0=0$ the length-three pair is
obtained by subtracting this pair from the old
length-one pair, and no length-two row appears.
For $b_0=1$ the quotient of $K_1$ by the radical
of $C_1$ is the split symmetric plane of W5.
Its form gives the length-two inertia $(1,1)$
by definition of $C_1$ and (W7), since
$\epsilon=-1$ and $J^2=1$. The plane $A$ has
one null line. Pairing it off as in W1 shows
that the pair lost from length three equals the
pair on $A$ plus $(1,1)$. In both cases the
length-one pair is arbitrary for $B,D$, has
both entries even for $C^*$, and is balanced
for $C$, its cover and $D^*$. The available
pairs are exactly those with the indicated
subtraction possible, by the subframe and
null-line constructions in W1. They give
different orbits by W6.

This is precisely (9.36) and the corrected (9.37).
For negative odd $\delta_0$ in the last line of
(9.37) the pair removed is $(t,t)$,
$t=(1-\delta_0)/2$, the new length-two pair is
$(1,1)$ and the new length-one pair is
$(t-1,t-1)$. The coefficient remains two. The
complex shape for the real input follows from
(W5). More generally the same complex shape
calculation without the real form works just
with $B$, using ordinary complex elimination in
W1 and the same open rank conditions in W2–W4.
Thus the complex collapse uses $\epsilon$ and
the signed split uses $\dot\epsilon$, as required
by A06. Equation (W6) supplies the coefficient
of each actual output in (M2).

For the extension used in 9.5, the commuting linear
group acts on the smaller representation through a
finite-dimensional algebra by N3. In a product test
near the identity its value at $\exp hY$ is the
identity plus terms of order $h$ with coefficients
in that algebra. To see that these terms cannot
alter the leading degree, use the following trace
argument. Each fixed endomorphism $D$ commuting
with the smaller action acts locally finitely on
the finite compact spaces. Its minimal polynomial
on the whole pair divides the one in that algebra.
Split into generalized eigenspaces by the polynomial
projections, which are continuous on the given
action. They are given smooth actions of the same
kind, with admissible finite length pairs. A
nilpotent part times a commuting smoothed compact
finite test has trace zero by nilpotence. Approximate
as in T2. The functional for $D$ is therefore a
linear combination of the characters of these
summands. By L4 and L6 none has larger leading
degree than the initial action, since all top
measures are positive and add. Expand in a fixed
basis of the algebra, using a small physical chart
and the Schwartz estimates of M5 and L6. Only the
identity term survives. This proves that the Levi
cycle is exactly the old cycle with zero in the
linear coordinate, with no extra dimension factor.
Local product coordinates through a finite common
kernel use the same tangent Haar measures. Hence
the formula applies to each top real term of the
indicated shape. The direct proof on symbols of
[Proposition 9.5](../parabolic/sections.md)
does not require this trace argument.
