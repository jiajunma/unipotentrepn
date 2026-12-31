# The cycle of every good-parameter simple

[AC companion](README.md) · [#464](https://github.com/jiajunma/unipotentrepn/issues/464) · [#19](https://github.com/jiajunma/unipotentrepn/issues/19) · [JAMS 2.6 and 5.3](https://doi.org/10.1090/jams/1082) · [The constructed family](identification.md) · [The quaternionic case](divisors.md)

Use the six groups and good-parity dual diagrams of JAMS §§4–5, the actual ordered signatures, the full orthogonal groups and the genuine sector for the metaplectic group. Let $\mathcal O$ be the BV shape of H2, $I_\lambda$ the maximal stable ideal at the half-neutral parameter, and $F$ a signed orbit in the top slice. For a pair module $M$ write $m_F(M)$ for the ordinary dimension of its coefficient in the full cycle. For the fixed real form we prove the following.

1. Every simple pair module killed by $I_\lambda$ has a nonzero top cycle. It has one admissible line on each of a set of **distinct** signed orbits, with multiplicity one.
2. If no designated pair is positively balanced, each such module has just one line in its entire cycle. The cycle gives a bijection with all admissible orbit data at this signature. The constructions of 5.1, with precisely the final twists in 5.2, exhaust these classes.
3. The two assertions hold also on the actual smooth packet. In the two quaternionic types the signed orbit alone suffices, and the packet and signed fibre are both empty outside the quasi-distinguished case.

We give the ordinary argument, since [OS3](divisors.md#os3-exhaustion-in-the-stated-ranges) and [HC4](identification.md#hc4-unconditional-tests-for-arbitrary-members) give the starred result. No estimate from the coherent continuation count of a real packet is used.

## OD1. Multiplicities, including repeated pairs

For the ordinary types induct on the number of positive rows of the dual list. Use **all** simple pair modules at each signature, so that a smaller simple found algebraically is included. Finite generation follows by taking the compact span of a nonzero vector and applying the enveloping algebra. Admissibility follows by the finite-orbit argument in [SC2](symplectic-source.md#sc2-the-stabilizer-calculation). By [SR4](single-reduction.md#sr4-central-action-quotient-and-support) the orbit bound is the correct one, and [N2](detection.md#n2-detecting-any-nonzero-bounded-module) gives a nonzero top coefficient. By [OF1–OF4](half-trace.md) every such coefficient is a sum of admissible lines with nonnegative multiplicities, on its reduced layer. Thus it suffices to prove $m_F(M)\le1$ separately for each contributing $F$.

The zero orbits, including the empty lists, are covered by [PG2](good-pairs.md#pg2-the-two-base-tests-on-arbitrary-pairs). In the empty $B$ case the orthogonal space has dimension one. Either fixed signature has its two characters, each giving one line at zero. In the empty $D$ case there is only one. In rank zero the prescribed genuine sector has just the sign on the covering kernel. These are statements about individual simples. The zero-orbit argument also covers positive lists yielding that shape.

For any other list form the coupled module of [OQ1–OQ3](coupled.md), using exactly the ideal for the shorter list from H2. Fix the contributing $F$. The following are the two steps.

| Target | Source for this $F$ | Comparison |
|---|---|---|
| $C,M$ | The full smaller orthogonal pair with the ordered signature of SC3. The residual sign, if needed, is given by SC1. | [SC3](symplectic-source.md#sc3-the-sign-and-the-length) gives $0<m_F(M)\le m_{F'}(T)$, with equality for $d=0$. |
| $B,D$ | The smaller symplectic or metaplectic pair in the sector of (GC10). | [GC5](transverse.md#gc5-equality-of-the-two-lengths) gives $m_F(M)=m_{F'}(T)>0$. |

In both rows $T$ is simple, is killed by the preceding maximal ideal and has a top point in the prescribed $F'$. These facts follow in the first row by [MR1–MR4](mixed-rank.md) and SC2. In the second row they follow by [GW3–GW6](witt-frames.md) and GC2–GC4. Thus induction gives $m_{F'}(T)=1$. A nonzero subspace of a line has dimension one, so even when a residual reflection occurs the original coefficient has dimension one. This proves assertion 1. Different choices of $F$ in this argument are allowed to give different smaller simples.

## OD2. A finite upper bound at a single signed orbit

Suppose now that the dual list is quasi-distinguished as in Definition 4.8. In types $C,M$ the designated pairs start at positions $(1,2),(3,4),\ldots$. In $B,D$ they start at $(2,3),(4,5),\ldots$. Empty pairs do not count. Deleting the first row and changing type retains exactly the designated pairs not involving it. Thus every subsequent deletion has zero excess by H2. In particular (GZ) applies in every orthogonal step.

For a fixed $F$ write $\mathcal A(F)$ for the set of admissible lines at that orbit. We prove by induction that any finite list of pairwise nonisomorphic simple pair modules of the stated ideal and sector with $m_F(M)>0$ has size at most
$$
                              |\mathcal A(F)|.
 \tag{OD}
$$
There is no finiteness premise on the collection of simples. For a zero orbit this follows by evaluation at zero as in HC4. For any step the empty list needs no argument. If the list is nonempty, both $\mathcal A(F)$ and the line set for the smaller $F'$ below are nonempty by OD1.

At zero excess the smaller signed orbit is determined by $F$ in **both** directions of descent. Divide the defining space by the kernel of $x$, use the form $B_W(u,xv)$ and reverse the grading as in T1. A chain of length $l>1$ loses its bottom. Its new bottom had the opposite sign to the old one, so reversal makes the new sign the old bottom sign. Chains of length one disappear. The compact signature of this smaller space and its signed point are therefore fixed before choosing any of the modules on the list. The choices of bases, frame charts and polarizations may be fixed once for this $F$. For example all the modules see the same joint point by transitivity in OQ3.

The number of line choices is especially simple. For a nonempty line set [M1](marks.md#m1-why-the-marks-classify-the-lines) gives one determinant bit for each nonempty orthogonal primitive sign space, and no other freedom. Indeed division by a fixed admissible line has zero differential, is trivial on the covering kernel, and every permitted determinant product occurs by multiplying the fixed line. In $C,M$ the orthogonal primitive factors are at even lengths, in $B,D$ at odd lengths. Thus shortening gives
$$
   |\mathcal A(F)|=
   \begin{cases}
     |\mathcal A(F')|, & C,M,\\
     2^{[w_1>0]+[w_2>0]}|\mathcal A(F')|, & B,D ,
   \end{cases}
 \tag{OD2}
$$
where the $w_i$ are the numbers of length-one chains of the two signs. There is no determinant constraint coupling the two signs because the target orthogonal group is full.

For $C,M$, the same positive polarization works for the whole list by SC1. The smaller simples are pairwise distinct by SC3. Apply (OD) in the smaller signature and the first line of (OD2). For $B,D$, record the two bits in (GW2) for each member. By [GZ5](missing-sign.md#gz5-the-exact-number-of-available-bits) there are at most $2^{[w_1>0]+[w_2>0]}$ choices. In each part with fixed bits the smaller simples are pairwise distinct by GC4. Apply the smaller inequality to each part and sum using the second line of (OD2). This proves (OD) including the cases with no length-one chain on a specified side. We have used only the **number** of choices in (GW2). Equating their values with the primitive marks would require a character calculation and is unnecessary.

## OD3. Filling the bound and passing to smooth classes

By [H7](histories.md#h7-what-the-cycle-determines), in the quasi-distinguished case the finite map of corrected paintings with its indicated determinant choice gives precisely one label for every admissible line, with **that line alone** as its predicted cycle. This uses the actual fixed-signature form of [Proposition 4.11](../../../CombUnipotent/Homogeneous/Proposition411.lean). By [HC1–HC3](identification.md) the corresponding representation has the prescribed ideal and sector, is simple and has this actual cycle. Its compact-finite module is simple by [AS3](smooth.md#as3-closures-subquotients-and-the-graph). These modules are distinct already by their cycles in this case.

For each $F$ this produces $|\mathcal A(F)|$ members in (OD). Any further simple with positive coefficient there must equal one of these members, since adjoining it as an extra distinct member contradicts (OD). Thus a simple meeting $F$ has only this orbit in its top and is determined by its line there. Every nonzero simple meets some $F$ by OD1. If there is no $F$ the packet is empty. This proves assertion 2, including uniqueness among simple pair modules for which no globalization was initially assumed.

For the smooth packet, the given representations have simple compact-finite modules by AS3. Conversely the constructed representatives are already smooth in the required category by HC1–HC3. When a pair isomorphism identifies the compact-finite modules of two such given smooth classes, [AS6](smooth.md#as6-from-a-polynomial-estimate-to-closed-image) identifies the classes. The associated cycle is computed on the compact-finite module. This proves assertion 3 in the ordinary cases. The starred conclusion follows from OS3 in the quasi-distinguished case, and from the column parity obstruction in HC4 otherwise.

**Range of the result.** These arguments give both parts of JAMS 5.3 in the entire stated domain of good parity, including Theorem 2.6 and the quaternionic remark. They give exhaustion in 5.2 and 3.16 for the quasi-distinguished inputs and all starred inputs. For an ordinary list with a positively balanced pair, OD1 proves the multiplicity statement for every member. The proof of (OD) uses zero excess throughout and gives no assertion of a single orbit or of exhaustion for such a list. In particular there is no step deducing 5.2 from 5.3(a).

## OD4. Short tests for the induction

* A type $D$ zero orbit at signature $(1,1)$ has two orthogonal sign factors at length one and four lines. Replacing the full compact group by its determinant-one subgroup would already change (OD2).
* A type $M$ dual row of length two has target columns $(1,1)$. The two nonzero signed orbits shorten to the two possible orthogonal line signatures of empty $B$. Each fibre has two lines. In (OD) one must keep the signature **before** counting the lines.
* For the type $C$ list $(3,3,1)$ the first deletion has excess one. OD1 still applies, using the reflection invariants of (OQ5). The argument of OD2 cannot use the first displayed line of (OD2) for this deletion.
* In type $D$ with list $(5,3,1,1)$ the designated pair $(3,1)$ is strict. There can be a divisor on a signed boundary as in OS4. OD2 applies also there, since the rank proof for a missing determinant uses the smaller symplectic support and allows that divisor.

For [#464](https://github.com/jiajunma/unipotentrepn/issues/464) the proposed targets are `BMSZ.AC.DualDescent.ordinary_multiplicity_one` and `quasi_ordinary_packet_cycle`, with `fixed_orbit_upper` for (OD). OD1 and OD2 need no hypothesis about the constructed representations. OD3 uses their existence and their actual cycle only after the upper bound is proved.
