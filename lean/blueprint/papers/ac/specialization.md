# Changing the order of specialization

[AC theory](../AC.md) · [#336](https://github.com/jiajunma/unipotentrepn/issues/336) · parent [#17](https://github.com/jiajunma/unipotentrepn/issues/17) · [JAMS §9.6](https://doi.org/10.1090/jams/1082)

**Purpose.** In normalized induction there are two accessible fibres. One is the associated graded module of a single induced representation. The other is a degeneration of a bundle on a family of explicitly described semisimple translates. Comparing dimensions of compact types would lose the position of the support. We compare classes of equivariant modules by two elementary calculations. This page proves the algebraic comparison in natural language. The names in the last section are proposed interfaces.

## S1. What a class remembers

Use a polynomial ring $R=\mathbf C[V]$ with a linear action of a complex algebraic group $K$. Write $D$ for an invariant closed set which is a **finite union of orbits**. In the application $V=\mathfrak p$, $D$ is its nilpotent cone and $K$ is the complexified compact group, with its finite cover. Finiteness follows by the [signed kernel array](../../../CombUnipotent/AC/FinitePieces.lean). Orbits are locally closed, by the rank equalities for this array. The argument also works for a general finite orbit stratification by locally closed orbits. No connectedness assumption occurs.

Let $G(D)$ be the abelian group on isomorphism classes of finitely generated rational $K$-equivariant $R$-modules with set-theoretic support in $D$, modulo $[B]=[A]+[C]$ for each equivariant short exact sequence $0\to A\to B\to C\to0$. The supports of subquotients stay in $D$ and support takes unions on extensions, by localization. In particular a high power of the ideal of $D$ kills each module. A common exponent follows by applying the radical criterion to finitely many generators of the ideal. We forget the integer grading when taking classes. Retain the group action, even on the kernel of a covering map.

**Closed inclusion lemma.** If $D'\subset D$ is closed and invariant, $G(D')\to G(D)$ is injective. In consequence

* equal classes of **actual** modules have equal support,
* after any common closed support bound, their top cycle classes agree at every open orbit of the bound.

Here is a proof by modules and relations. It is useful when a computation passes through terms of larger support than either answer.

### Removing one open orbit

Choose a maximal orbit $O$ outside $D'$ for the closure order. It is open in $D$, since the other finitely many orbit closures miss it. Put $B=D\setminus O$. Call a module small when supported in $B$. Call a map an isomorphism along $O$ if its kernel and cokernel are small. We use three elementary facts.

1. There is a nonnegative additive integer $l(M)$ which vanishes exactly on small modules. Sum the lengths of $M_{\mathfrak q}$ for the generic primes of the components of $\overline O$. These are minimal primes of $D$. At each such prime a power of the maximal ideal kills the localization, giving finite length by its power filtration. If a support meets $O$ it contains $\overline O$ by equivariance. Conversely a small support misses each generic prime. One can instead use any one of the primes because $K$ acts transitively on $O$.
2. Call $M$ elementary when $l(M)>0$ and every equivariant submodule or its quotient is small. Every module has a finite filtration with factors small or elementary. Split at a submodule for which both lengths are positive and recurse on the two smaller integers. The ideal $J$ of $\overline O$ kills an elementary module along $O$. Indeed $J^aM$ is small for some $a$, and already $JM$ is small since $M/JM$ has positive length by the local Nakayama lemma.
3. An elementary module along $O$ is a nonzero vector bundle there. Reduce by $JM$. On a component away from the others choose a basis over the fraction field. Clearing the denominators of generators and relations gives freeness on a nonempty principal open. Translate over $O$. As the orbit is open in its reduced closure, we may shrink away from $B$ in making these computations. More explicitly one localizes on finitely many principal opens covering $O$ in $V\setminus B$. A finite equivariant module supported on $D$ vanishes along $O$ exactly when it vanishes on this cover.

A submodule given compatibly along $O$ can be pulled back to a submodule of $M$ by requiring membership on every open of that cover. Localizing recovers it. Indeed an element belonging on one open belongs on each overlap, so multiplication of its numerator by a high enough power of the first denominator gives membership on the finitely many other opens. Equivariance of the condition implies equivariance of the pullback. This applies also to graphs inside a direct sum. In particular every equivariant endomorphism of the bundle of an elementary module is scalar. Choose an eigenvalue on one complex fibre. The kernel after subtracting that scalar is a nonzero subbundle by transitivity and constant rank. A proper such kernel would pull back to a submodule with both lengths positive. Vanishing of the resulting difference follows on the reduced orbit from vanishing on every fibre.

### The index of a map

For an isomorphism $f:M\to N$ along $O$ define
$$
i(f)=[\operatorname{coker} f]-[\ker f]\in G(B).
$$
The kernel and cokernel sequence for two composable maps gives $i(gf)=i(g)+i(f)$. All six terms are small. For an isomorphism $\phi$ of the restrictions of two elementary modules take the inverse image $Q\subset M\oplus N$ of its graph as above. With projections $p,q$ define
$$
d(M,N;\phi)=i(q)-i(p).
$$
Replacing $Q$ by any module mapping to that graph by an isomorphism along $O$ gives the same difference by composition. A pair of maps with the same restricted graph factors through the inverse image. For a composition take the fibre product of the two graphs over the intermediate module. Localization is exact, so the two new projections to the graphs are isomorphisms along $O$. Subtracting their indices proves additivity of $d$ under composition. Any two choices of $\phi$ differ by a nonzero scalar on the target. Scalar multiplication lifts to a global automorphism of index zero. We can consequently write $d(M,N)$ when the restrictions are isomorphic. For an actual map $f:M\to N$ which is an isomorphism along $O$, its graph gives $d(M,N)=i(f)$.

### A retraction by finite filtrations

Choose one representative $E$ for each isomorphism type of restriction of an elementary module that occurs. Give a small factor value $[M]\in G(B)$ and an elementary factor value $d(E,M)$. These choices extend additively to any filtration of the indicated kind.

To check independence first refine a factor. In the small case this is a relation of $G(B)$. For an elementary factor $M$ and $L\subset M$ there are two possibilities. If $L$ is small, the projection has index $-[L]$. If $M/L$ is small, the inclusion has index $[M/L]$. In either case the two new values sum to the old one. To compare arbitrary filtrations $M_i,N_j$ in increasing order, insert $M_{i-1}+(M_i\cap N_j)$ and the symmetric terms. The corresponding quotients on both sides are
$$
\frac{M_i\cap N_j}{(M_{i-1}\cap N_j)+(M_i\cap N_{j-1})}.
$$
The isomorphisms follow by taking kernels of the two quotient maps. Refinements have the same total, so the value is independent. Concatenate a filtration of a submodule with the inverse images of a filtration of its quotient to prove additivity. This constructs a homomorphism $G(D)\to G(B)$ restricting to the identity on $G(B)$. Remove the remaining open orbits one at a time to prove the injection.

### Detecting support and top fibres

If $[M]=[N]$, first shrink to $\operatorname{Supp}M\cup\operatorname{Supp}N$ by the injection just proved. Any orbit in one support missing from the other lies below a maximal orbit with the same property. At that open orbit the integer $l$ contradicts equality. Thus the supports agree. For a common bound $D'$ use the injection again to move the equality to $G(D')$. For each open orbit take the fibres of the successive quotients by powers of $I(D')$ and add their classes in the representation group of the full stabilizer. This is additive. On the reduced pieces restriction is locally free by the basis argument above and exact on fibres by local splitting of the quotient. For a general exact sequence restrict the middle filtration to the submodule and project it to the quotient. The intersection refinement just displayed gives independence of the choice of filtration with reduced pieces. This is precisely [AC06](../AC.md#ac06-top-fibres-and-additivity). Its dimension at a point of an open orbit is the length at the generic prime of **one** component there, since every reduced piece has that constant rank. Summing lengths over all components as in the test $l$ would introduce an unwanted component factor in the cycle.

## S2. Specialization in one parameter

Let $P^\times$ be a finite equivariant $R[s,s^{-1}]$-module, $s$ fixed by $K$. A lattice is a finite equivariant $R[s]$-submodule $P$ which becomes $P^\times$ on inverting $s$. Take the $R[s]$-span of the finite-dimensional $K$-span of any finite set of generators. Multiplication by $s$ is injective. Its special support is **exactly**
$$
\overline{\operatorname{Supp} P^\times}\cap\{s=0\}.
$$
The annihilator of $P$ is the contraction of the localized one by injectivity. The vanishing set of this contraction is the closure, by localizing the radical or applying the Nullstellensatz with an inverse variable. At a point over zero Nakayama gives the assertion for $P/sP$.

Suppose this special support lies in $D$. The class $\partial_s[P^\times]=[P/sP]\in G(D)$ is independent of the lattice and additive. Here is the full torsion calculation. For a finite module $T$ supported over $s=0$ define
$$
\chi_s(T)=[T/sT]-[T[s]],\qquad T[s]=\ker(s:T\to T).
$$
Assume its support at zero is in $D$. The kernel and cokernel sequence gives additivity. A power of $s$ kills $T$, so the filtration by powers of $s$ gives $\chi_s(T)=0$, since the two terms agree for a factor killed by $s$. For two nested lattices the quotient is such a $T$. Its special support lies in that of the larger lattice. Apply the kernel and cokernel sequence again. For arbitrary lattices compare both with their sum. In a short exact sequence over $s\ne0$ intersect a middle lattice with the submodule and take its image in the quotient. These are finite by Noetherianity and are lattices by localization. The last is $s$-torsion-free, giving exactness modulo $s$.

For a finite $R[s]$-module $P_0$ with special support in $D$ the same argument gives
$$
[P_0/sP_0]-[P_0[s]]=[(P_0/T)/s(P_0/T)],
\qquad T=\bigcup_n P_0[s^n].
$$
The union stabilizes and the quotient is the image in the localization. The torsion has support in the special support of $P_0$ by Nakayama. Every class used here belongs to $G(D)$.

## S3. Two parameters

Let $U_t$ be the Rees algebra of $U(\mathfrak g)$ with PBW order, generated by $t$ and $\widetilde X=tX$ with
$[\widetilde X,\widetilde Y]=t\widetilde{[X,Y]}$. Put $A=U_t[s]$. Both parameters have degree one and are fixed by $K$. In the classical case PBW identifies $A/t$ with $S(\mathfrak g)[s]$ and $A/(s,t)$ with $S(\mathfrak g)$. The algebra is left Noetherian. Filter by the number of Lie letters, leaving $s,t$ in degree zero. Its graded ring is a quotient of the commutative polynomial ring on those letters over $\mathbf C[s,t]$. Lifting finitely many generators of the graded submodule and reducing the degree proves the module assertion, including for free modules of finite rank.

Let $L$ be a finite graded equivariant $A$-module on which both $s$ and $t$ act injectively. Assume that

* $\widetilde X$ acts as $t$ times the differential of the compact action for $X\in\mathfrak k$,
* each compact isotypic space of $L$ is finite over $\mathbf C[s,t]$.

Then the compact symbols act by zero on $C=L/(s,t)L$, a finite module over $R=\mathbf C[\mathfrak p]$ by the trace pairing. Each compact isotype in $C$ is finite dimensional by exactness of compact projection. A positive-degree homogeneous invariant raises degree in a finite-dimensional graded isotype and hence kills each vector after a power. A common power works for finitely many generators of $C$. In particular use the nonconstant coefficients of $\det(u-X)$, with zero coefficients omitted. Their common zero locus is the nilpotent cone by Cayley–Hamilton. Thus $C$ has support in $D$ as in S1. The argument needs no central character theorem.

Set
$$
L_t=L/tL,\qquad L_s=L/sL,\qquad
P=L_t/L_t[s^\infty],\qquad Q=L_s/L_s[t^\infty].
$$
**Interchange identity.** In $G(D)$ one has
$$
[P/sP]=[C]-[(tL\cap sL)/stL]=[Q/tQ].
$$
Indeed multiplication by $s$ gives $L_t[s]\simeq(tL\cap sL)/stL$. Injectivity of $s$ proves injectivity of the displayed map, and any representative in the intersection gives a preimage. Multiplication by $t$ gives $L_s[t]$ by the other description. These are equivariant maps of $A/(s,t)$-modules after forgetting degrees. Apply S2 to $L_t$ and its $s$-torsion. For $L_s$, which is generally noncommutative as an operator module, the identical kernel and cokernel sequence works. Its $t$-torsion is killed by a power by Noetherianity. The terms in the calculation are finite over $A/(s,t)$ and factor through $R$. We justify the support bound in this last calculation next.

For $T=L_s[t^\infty]$, $T/tT$ injects into $L_s/tL_s$ since $L_s/T$ is $t$-torsion-free. Each $t^jT/t^{j+1}T$ is a quotient of $T/tT$. Kernels and cokernels for the successive terms are supported in $D$ by these filtrations. This also proves the assertion about the intersection term. Hence both cancellations take place within the same group. The auxiliary module $C$ may have support larger than the two final modules. This is why S1 is needed. It descends the equality to their actual support, where it gives each top fibre separately.

## S4. How to recognize the two answers

Suppose $L_t[s^{-1}]$ is the prescribed commutative family $P^\times$, and $L_s[t^{-1}]$ is $I[t,t^{-1}]$ for the actual module $I$, with $\widetilde X$ acting by $tX$. Give $I$ degree zero in this localization. Then $P$ is a lattice as in S2. The graded image $Q$ in $I[t,t^{-1}]$ is of the form $\bigoplus G_jI\,t^j$. Multiplication by $t$ gives inclusions of the $G_jI$, finite generation gives a lower bound and finite-dimensional pieces, and localization gives exhaustivity. The action raises order by at most one and the compact group preserves the pieces. The symbol module $Q/tQ$ is finite over $S(\mathfrak p)$, hence this is a good filtration by [AC01](../AC.md#ac01-source-and-symbols). Consequently
$$
[\operatorname{gr} I]=\partial_s[P^\times]\quad\text{in }G(D).
$$
The same class holds for any other good filtration. Indeed two Rees lattices after a shift are nested with quotient killed by a power of $t$. Use the torsion argument in S3. Equivalently for the cycle one can use [AC07](../AC.md#ac07-independence-of-the-good-filtration). No set of generators uniform over all lines $s=zt$ enters S3 or S4.

## S5. The weak reading on the two axes

This is the passage from S4 to the ranks used in [the direct induction
argument](induction-proof.md) ([#336](https://github.com/jiajunma/unipotentrepn/issues/336),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)). Use the same
two reductions $W,Y$ and the same coordinate map as in the comparison of
classes. Fix **any** partition closure containing their common support.
Let $O$ be its table of open orbit representatives $x_i$ and $J$ its
defining ideal in the ambient polynomial ring $B$. For a Noetherian
$B$-module $E$ with $J^m E=0$, set $E_n=J^nE/J^{n+1}E$.

1. Each $J^nE$ is finitely generated by Noetherianity. Its quotient $E_n$
   is finite over $B$, so the fibre at $x_i$ has finite complex dimension.
   The weak reading assigns to $i$ the sum of these dimensions for
   $0\le n<m$. This is independent of $m$ since all subsequent powers
   and layers vanish. Two choices give the same sum by extending each
   to their maximum. Thus exhibiting one such sum identifies **all**
   readings of the module.
2. For the full stabilizer group at each orbit let $p_i$ retain the
   component of the integral class over $x_i$. The sum of the $p_i$ is
   the identity on a generator supported on any one orbit, hence on
   the whole Grothendieck group by additivity. Suppose $p_i z$ is the
   sum of the classes of the fibres of $E_n$ at $x_i$. Forgetting the
   stabilizer action on a single summand gives its dimension at $i$
   and zero elsewhere. The map from the subtype of representatives to
   signed diagrams sends this single coefficient to the same coefficient
   at the underlying diagram. Distribute the additive forgetful map over
   both sums, collect the coefficients at each $i$ and sum over $O$.
   The resulting cycle is exactly the reading in step 1. This argument
   also works for an empty table. If $m=0$ then $E=0$ and the sums are
   empty. No reducedness or purity of the support is used.
3. For a module with a valid mixed class, validity supplies Noetherianity,
   the killing power, a compatible action and its rationality. The ideal
   layer formula supplies the equalities for $p_i$ in step 2. For either
   reduction, restrict scalars along the coordinate map. The realization
   of its class supplies the same data and equalities directly.
   In particular, take two possibly different group actions realizing
   classes on the same reduction with the same coordinate map. Each
   forgotten class reads that module by step 3. By uniqueness in step 1
   the two weak cycles agree. No identification between the acting groups
   is necessary.
4. By S4 the two reductions realize the same class $z$ for the original
   cover and the same class $z'$ for the dual cover. Step 3 on $W$
   and uniqueness in step 1 identify the two forgotten classes, even
   though the representation groups need not agree. Step 3 on $Y$ gives
   the same reading. For every good filtration the mixed classes on the
   graded module are valid and equal to $z,z'$ respectively. Apply step 3
   and uniqueness again. This gives a single cycle, independent of both
   choices, with precisely the prescribed layer multiplicities.
5. For a local affine family satisfying the hypotheses of
   `cycle_of_affine_family`, take its lattice, restricted operators,
   parameter maps and the two saturated reductions unchanged. The last
   conclusion of that theorem gives S4 for these witnesses, so step 4
   applies to this very lattice. Constructing the punctured compact
   model in [#335](https://github.com/jiajunma/unipotentrepn/issues/335)
   and computing its signed graph multiplicities in
   [#338](https://github.com/jiajunma/unipotentrepn/issues/338) remain
   separate inputs.

## S6. Passing to the actual continuous representation

Let $N$ be the Harish-Chandra module in S5 over the same classical space
as a continuous genuine representation $\pi$ on a complex Fréchet space
$Y$. Require a complex-linear injection $p:N\to Y$ whose image contains
every compact-finite vector. For each element of the real compact group
let a given element of the algebraic cover act compatibly with $p$.
Require a differential of $\pi$ along the specified native paths. Its
coordinate operators must intertwine via $p$ with the Lie operators of
$N$ in the directions used by the symbol construction. These conditions
concern the representation and the embedding. None refers to a cycle.

Take a good filtration $T$ of $N$. The filtration of $Y$ with pieces
$p(T_n)$ is good for $\pi$. The differential on coordinates agrees with
the filtered operators by the direction identity for $T$. Compact
stability follows from the intertwining condition, and each piece is
finite dimensional as a linear image. Every compact-finite vector has
a preimage by hypothesis, and this preimage lies in some $T_n$. The
induced map of graded modules is linear over the ambient polynomial
ring. It is onto by construction and injective because a vector mapping
into the previous filtered piece already belongs to that piece by
injectivity of $p$. The graded image is therefore finite.

The isomorphism transports each power submodule, hence each layer and
its ordinary point fibres. Their dimensions and the weak reading in S5
are unchanged. This proves the rank condition on an actual good
filtration of $\pi$. Continuity gives the adjoint covariance and the
compact averaging conditions on the Fréchet space. Apply the genuine
rank recognition theorem to obtain the weak assignment of $\pi$.
Its equivariance for the identity isomorphism forces uniqueness. Thus
the assignment and both reduction readings hold for exactly the same
cycles, including zero. Constructing the injection and verifying the
intertwining identities for the normalized induced model is a further
step in [#335](https://github.com/jiajunma/unipotentrepn/issues/335).

## Tests and implementation order

* Take $L=(s,t)\subset\mathbf C[s,t]$ and $\mathfrak g=0$. At the origin $C$ has dimension two, with basis the images of $s,t$. The intersection is generated modulo $stL$ by $st$ and has dimension one. Both lattices specialize to dimension one. Omitting the kernel produces the wrong number.
* On the nilpotent line in a slice of the split rank-one symplectic pair take $\mathbf C[u]/(u^2)$, supported at the origin, with $u$ a weight coordinate. Its reduced fibre is one-dimensional. The power filtration contributes the trivial character and the character of $u$. The rank at the point is two. This also tests detection after removing the punctured line.
* Forgetting equivariance breaks the closed inclusion lemma even for $\{0\}\subset\mathbf A^1$. Multiplication by the coordinate on $\mathbf C[u]$ gives the point class zero in the larger ordinary group. In the equivariant example the source of the multiplication map has a weight twist.

For [#336](https://github.com/jiajunma/unipotentrepn/issues/336) the suggested order is `BMSZ.AC.Orbit.open_index`, `closed_injective`, `specialization_additive`, `BMSZ.AC.Rees.iterated_specialization`. Use a free abelian group on modules modulo exact relations, or the universal property for functions additive on short exact sequences. A category of schemes, derived functors, equivariant $K_1$ and an injectivity theorem for compact characters can all be omitted. The finite-cover tests use the same local actions as [Definition 8.1](../../../CombUnipotent/AC/Equivariant.lean). The top restriction is the one in [BundleExact](../../../CombUnipotent/AC/BundleExact.lean).
