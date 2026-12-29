# Proof tasks and dependencies

The [paper concordance](README.md) and its [evidence table](entries.tsv)
give each statement, the range proved in Lean and the external inputs.
Each issue lists the paper numbers it covers. Keep the issue number
and links to merged proofs when the task is closed.

| Priority | Scope | Issues |
|---|---|---:|
| [P0](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP0) | Main theorem, integral estimates, counting, reduction and cycles | 12 |
| [P1](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP1) | Prerequisites in combinatorics, geometry and representation theory | 169 |
| [P2](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP2) | Independent background results and worked examples | 2 |

## Order of work

Priority measures the impact on the main theorem. Work through the prerequisites
of a task first. A theorem used as an external input needs an explicit Lean
statement and a check of its hypotheses at each use.

1. [#1](https://github.com/jiajunma/unipotentrepn/issues/1) is proved in [32ac3f5](https://github.com/jiajunma/unipotentrepn/commit/32ac3f5). The integral work in [#2](https://github.com/jiajunma/unipotentrepn/issues/2) includes [the first lift](https://github.com/jiajunma/unipotentrepn/commit/26165ec) and [one source exponent for both lifts](https://github.com/jiajunma/unipotentrepn/commit/8a324bf). The [two integral radicals](https://github.com/jiajunma/unipotentrepn/commit/fa114db7), [unitarity with a prescribed dual](https://github.com/jiajunma/unipotentrepn/commit/8fea3bce) in [#76](https://github.com/jiajunma/unipotentrepn/issues/76), [the map in (7.7)](https://github.com/jiajunma/unipotentrepn/commit/4b953a6c) and [both smooth duals](../../CombUnipotent/Analysis/NativeSmoothDouble.lean) are verified in [the ledger](VERIFICATION.md).
2. The two parts of [#4](https://github.com/jiajunma/unipotentrepn/issues/4) are [the symplectic and metaplectic image](https://github.com/jiajunma/unipotentrepn/commit/e447ef1) and [the quaternionic cell bijection](https://github.com/jiajunma/unipotentrepn/commit/0b0a4af). The [Cartan test](https://github.com/jiajunma/unipotentrepn/commit/7c2f72f) and [both induction formulas](../../CombUnipotent/CountingProof/WeylLemma84.lean) settle [#5](https://github.com/jiajunma/unipotentrepn/issues/5). The [worked examples](VERIFICATION.md#worked-examples-in-21) settle [#21](https://github.com/jiajunma/unipotentrepn/issues/21) at their stated scope. The C-2.27 representation inputs remain under [#14](https://github.com/jiajunma/unipotentrepn/issues/14).
3. Use the corrected integral estimates from [#2](https://github.com/jiajunma/unipotentrepn/issues/2) for the Rallis and cycle comparisons in [#3](https://github.com/jiajunma/unipotentrepn/issues/3). For [#6](https://github.com/jiajunma/unipotentrepn/issues/6), [687e3773](https://github.com/jiajunma/unipotentrepn/commit/687e3773442a82bd7a3f72157a7272e2ecf9ab6c) proves that a prescribed maximal $J$-stable totally isotropic $X$ gives a Siegel plane exactly when the signature is split. [R125](https://github.com/jiajunma/unipotentrepn/blob/a88d4f22cbf496cf8969de88eb0566c7bd73d487/lean/blueprint/papers/replays.tsv#L1091-L1130) records the 40 verified declarations. [#7](https://github.com/jiajunma/unipotentrepn/issues/7) is closed. [Smooth Stone–von Neumann](https://github.com/jiajunma/unipotentrepn/commit/e5e4a3a9) and the [unique normalized extension](https://github.com/jiajunma/unipotentrepn/commit/c8e286f0) are proved on arbitrary smooth models of moderate growth. See [R126–R130](VERIFICATION.md). Check the signature hypotheses and the cover inputs from [#10](https://github.com/jiajunma/unipotentrepn/issues/10) at each use.
4. For counting, follow [#11](https://github.com/jiajunma/unipotentrepn/issues/11), [#12](https://github.com/jiajunma/unipotentrepn/issues/12), [#13](https://github.com/jiajunma/unipotentrepn/issues/13) and [#14](https://github.com/jiajunma/unipotentrepn/issues/14). Use [#9](https://github.com/jiajunma/unipotentrepn/issues/9) and [#14](https://github.com/jiajunma/unipotentrepn/issues/14) for [#15](https://github.com/jiajunma/unipotentrepn/issues/15). The cycle calculations use [#8](https://github.com/jiajunma/unipotentrepn/issues/8), [#16](https://github.com/jiajunma/unipotentrepn/issues/16) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17).
5. Combine [#15](https://github.com/jiajunma/unipotentrepn/issues/15) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17) in [#18](https://github.com/jiajunma/unipotentrepn/issues/18). Assemble the two papers in [#19](https://github.com/jiajunma/unipotentrepn/issues/19). Record the remaining external references in [#20](https://github.com/jiajunma/unipotentrepn/issues/20).

## Issue index

| Task | Priority | Issue | Goal | Prerequisites |
|---|---|---|---|---|
| AT | P0 | [#1](https://github.com/jiajunma/unipotentrepn/issues/1) | Deduce convergence of the trivial source in JAMS Example 6.10 | — |
| AN | P0 | [#2](https://github.com/jiajunma/unipotentrepn/issues/2) | Apply the corrected integral estimates to the smooth representations and their quotients | [#1](https://github.com/jiajunma/unipotentrepn/issues/1), [#76](https://github.com/jiajunma/unipotentrepn/issues/76) |
| AUD | P0 | [#76](https://github.com/jiajunma/unipotentrepn/issues/76) | Prove A-6.15 for an independently prescribed smooth dual | [#1](https://github.com/jiajunma/unipotentrepn/issues/1) |
| DB | P0 | [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Identify the doubling comparison, second lift and weak cycle | [#2](https://github.com/jiajunma/unipotentrepn/issues/2) |
| CT | P0 | [#14](https://github.com/jiajunma/unipotentrepn/issues/14) | Deduce the six real group counts from weighted wall specialization | [#12](https://github.com/jiajunma/unipotentrepn/issues/12), [#13](https://github.com/jiajunma/unipotentrepn/issues/13), [#5](https://github.com/jiajunma/unipotentrepn/issues/5) |
| RE | P0 | [#15](https://github.com/jiajunma/unipotentrepn/issues/15) | Prove parity reduction and the fine constituent comparison for normalized induction | [#14](https://github.com/jiajunma/unipotentrepn/issues/14), [#9](https://github.com/jiajunma/unipotentrepn/issues/9) |
| CY | P0 | [#16](https://github.com/jiajunma/unipotentrepn/issues/16) | Prove the moment map, graded module and associated cycle comparisons | [#8](https://github.com/jiajunma/unipotentrepn/issues/8), [#3](https://github.com/jiajunma/unipotentrepn/issues/3), [#26](https://github.com/jiajunma/unipotentrepn/issues/26), [#17](https://github.com/jiajunma/unipotentrepn/issues/17), [#39](https://github.com/jiajunma/unipotentrepn/issues/39), [#49](https://github.com/jiajunma/unipotentrepn/issues/49), [#50](https://github.com/jiajunma/unipotentrepn/issues/50), [#53](https://github.com/jiajunma/unipotentrepn/issues/53), [#54](https://github.com/jiajunma/unipotentrepn/issues/54), [#55](https://github.com/jiajunma/unipotentrepn/issues/55), [#56](https://github.com/jiajunma/unipotentrepn/issues/56), [#57](https://github.com/jiajunma/unipotentrepn/issues/57), [#58](https://github.com/jiajunma/unipotentrepn/issues/58), [#59](https://github.com/jiajunma/unipotentrepn/issues/59), [#137](https://github.com/jiajunma/unipotentrepn/issues/137), [#138](https://github.com/jiajunma/unipotentrepn/issues/138), [#149](https://github.com/jiajunma/unipotentrepn/issues/149), [#156](https://github.com/jiajunma/unipotentrepn/issues/156), [#171](https://github.com/jiajunma/unipotentrepn/issues/171) |
| WF | P0 | [#17](https://github.com/jiajunma/unipotentrepn/issues/17) | Apply orbit induction and wavefront cycles from the appendix to 9.5 and 10.5 | [#8](https://github.com/jiajunma/unipotentrepn/issues/8) |
| MI | P0 | [#18](https://github.com/jiajunma/unipotentrepn/issues/18) | Pass from the connected packet to the full group in mixed parity | [#15](https://github.com/jiajunma/unipotentrepn/issues/15), [#17](https://github.com/jiajunma/unipotentrepn/issues/17) |
| PA | P0 | [#19](https://github.com/jiajunma/unipotentrepn/issues/19) | Prove the JAMS classification and unitarity theorem on a single real group and parameter | [#2](https://github.com/jiajunma/unipotentrepn/issues/2), [#3](https://github.com/jiajunma/unipotentrepn/issues/3), [#16](https://github.com/jiajunma/unipotentrepn/issues/16), [#17](https://github.com/jiajunma/unipotentrepn/issues/17), [#14](https://github.com/jiajunma/unipotentrepn/issues/14), [#18](https://github.com/jiajunma/unipotentrepn/issues/18), [#26](https://github.com/jiajunma/unipotentrepn/issues/26), [#27](https://github.com/jiajunma/unipotentrepn/issues/27), [#173](https://github.com/jiajunma/unipotentrepn/issues/173) |
| TLF | P0 | [#26](https://github.com/jiajunma/unipotentrepn/issues/26) | Prove smooth closure and finite length for full theta on the classical covers | [#7](https://github.com/jiajunma/unipotentrepn/issues/7), [#60](https://github.com/jiajunma/unipotentrepn/issues/60) |
| HD | P0 | [#27](https://github.com/jiajunma/unipotentrepn/issues/27) | Prove the real Howe graph, multiplicity one and the unique simple head | [#7](https://github.com/jiajunma/unipotentrepn/issues/7), [#26](https://github.com/jiajunma/unipotentrepn/issues/26) for existence of the head |
| DS | P1 | [#4](https://github.com/jiajunma/unipotentrepn/issues/4) | Prove the full image of descent at rank zero in Counting 10.8 | — |
| WL | P1 | [#5](https://github.com/jiajunma/unipotentrepn/issues/5) | Construct the induced representation isomorphisms of Counting 8.4 | — |
| FL | P1 | [#6](https://github.com/jiajunma/unipotentrepn/issues/6) | Construct complementary totally isotropic subspaces of a split standard space | — |
| AH | P1 | [#7](https://github.com/jiajunma/unipotentrepn/issues/7) | State the classical inputs on the Heisenberg action, extension and vacuum characters | — |
| GE | P1 | [#8](https://github.com/jiajunma/unipotentrepn/issues/8) | Compute orbit data, stabilizer lifts and the two induced orbits in the appendix | [#78](https://github.com/jiajunma/unipotentrepn/issues/78), [#89](https://github.com/jiajunma/unipotentrepn/issues/89), [#159](https://github.com/jiajunma/unipotentrepn/issues/159), [#160](https://github.com/jiajunma/unipotentrepn/issues/160), [#161](https://github.com/jiajunma/unipotentrepn/issues/161), [#162](https://github.com/jiajunma/unipotentrepn/issues/162), [#163](https://github.com/jiajunma/unipotentrepn/issues/163), [#164](https://github.com/jiajunma/unipotentrepn/issues/164) |
| GEQ | P1 | [#77](https://github.com/jiajunma/unipotentrepn/issues/77) | Lift the real centralizer action and classify maximal leading entries on the radical quotient | — |
| GES | P1 | [#78](https://github.com/jiajunma/unipotentrepn/issues/78) | Prove choice independence and the inverse from regular planes to induced orbits in JAMS A.7 | [#77](https://github.com/jiajunma/unipotentrepn/issues/77) |
| BD | P1 | [#88](https://github.com/jiajunma/unipotentrepn/issues/88) | Identify polynomial equivariant descent data with full stabilizer representations and compare ordered K groups | — |
| BA | P1 | [#89](https://github.com/jiajunma/unipotentrepn/issues/89) | Compare algebraic bundles on classical orbits with their polynomial pullbacks and descent data | [#88](https://github.com/jiajunma/unipotentrepn/issues/88), [#94](https://github.com/jiajunma/unipotentrepn/issues/94), [#95](https://github.com/jiajunma/unipotentrepn/issues/95), [#103](https://github.com/jiajunma/unipotentrepn/issues/103), [#108](https://github.com/jiajunma/unipotentrepn/issues/108), [#109](https://github.com/jiajunma/unipotentrepn/issues/109), [#129](https://github.com/jiajunma/unipotentrepn/issues/129), [#131](https://github.com/jiajunma/unipotentrepn/issues/131), [#132](https://github.com/jiajunma/unipotentrepn/issues/132), [#148](https://github.com/jiajunma/unipotentrepn/issues/148) |
| BSP | P1 | [#94](https://github.com/jiajunma/unipotentrepn/issues/94) | Specialize a finitely generated algebra over a minimal component and detect a nonempty open set | — |
| BGS | P1 | [#95](https://github.com/jiajunma/unipotentrepn/issues/95) | Descend finite matrix cocycles over an algebraic closure to a basis over the generic field | [#88](https://github.com/jiajunma/unipotentrepn/issues/88) |
| BOF | P1 | [#103](https://github.com/jiajunma/unipotentrepn/issues/103) | Construct a polynomial frame on a nonempty open set from closed-fibre cocycle identities | [#94](https://github.com/jiajunma/unipotentrepn/issues/94), [#95](https://github.com/jiajunma/unipotentrepn/issues/95) |
| BQR | P1 | [#108](https://github.com/jiajunma/unipotentrepn/issues/108) | Descend regular functions on homogeneous spaces at every orbit point | [#103](https://github.com/jiajunma/unipotentrepn/issues/103) |
| BCP | P1 | [#109](https://github.com/jiajunma/unipotentrepn/issues/109) | Identify the coordinate rings and all complex points of the classical covers and orbit maps | [#88](https://github.com/jiajunma/unipotentrepn/issues/88) |
| BAT | P1 | [#129](https://github.com/jiajunma/unipotentrepn/issues/129) | Construct equivariant algebraic bundles from every regular stabilizer action | [#103](https://github.com/jiajunma/unipotentrepn/issues/103), [#108](https://github.com/jiajunma/unipotentrepn/issues/108), [#109](https://github.com/jiajunma/unipotentrepn/issues/109) |
| BEQ | P1 | [#131](https://github.com/jiajunma/unipotentrepn/issues/131) | Identify the exact categories of equivariant bundles, descent data and stabilizer representations | [#88](https://github.com/jiajunma/unipotentrepn/issues/88), [#129](https://github.com/jiajunma/unipotentrepn/issues/129) |
| BADM | P1 | [#132](https://github.com/jiajunma/unipotentrepn/issues/132) | Transfer admissibility in Definition 4.2 across the algebraic bundle equivalence | [#129](https://github.com/jiajunma/unipotentrepn/issues/129), [#131](https://github.com/jiajunma/unipotentrepn/issues/131) |
| BLC | P1 | [#148](https://github.com/jiajunma/unipotentrepn/issues/148) | Classify the admissible bundles on classical nilpotent orbits as lines | [#132](https://github.com/jiajunma/unipotentrepn/issues/132) |
| GMK | P1 | [#159](https://github.com/jiajunma/unipotentrepn/issues/159) | Identify geometric line classes and their marked cycles in (9.16) | [#148](https://github.com/jiajunma/unipotentrepn/issues/148) |
| GLA | P1 | [#160](https://github.com/jiajunma/unipotentrepn/issues/160) | Prove Lemma 8.23 on the actual stabilizer quotient and orbit bundles | [#148](https://github.com/jiajunma/unipotentrepn/issues/148) |
| GLM | P1 | [#161](https://github.com/jiajunma/unipotentrepn/issues/161) | Prove Proposition 9.4 on the geometric map and on the free groups of data | [#159](https://github.com/jiajunma/unipotentrepn/issues/159), [#160](https://github.com/jiajunma/unipotentrepn/issues/160) |
| GCS | P1 | [#162](https://github.com/jiajunma/unipotentrepn/issues/162) | Prove Corollary 8.24 and Proposition 4.10 for the recursive geometric cycle | [#161](https://github.com/jiajunma/unipotentrepn/issues/161) |
| GCQ | P1 | [#163](https://github.com/jiajunma/unipotentrepn/issues/163) | Transport Propositions 4.11 through 4.13 to the actual orbit bundle classes | [#162](https://github.com/jiajunma/unipotentrepn/issues/162) |
| GDE | P1 | [#164](https://github.com/jiajunma/unipotentrepn/issues/164) | Detect every nonzero positive subcycle in the second geometric lift of Lemma 10.4 | [#131](https://github.com/jiajunma/unipotentrepn/issues/131) |
| TY | P1 | [#9](https://github.com/jiajunma/unipotentrepn/issues/9) | Prove the type A Cartan decomposition, unitary reduction and recursive unitarity | [#67](https://github.com/jiajunma/unipotentrepn/issues/67), [#79](https://github.com/jiajunma/unipotentrepn/issues/79), [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#92](https://github.com/jiajunma/unipotentrepn/issues/92), [#96](https://github.com/jiajunma/unipotentrepn/issues/96), [#98](https://github.com/jiajunma/unipotentrepn/issues/98), [#104](https://github.com/jiajunma/unipotentrepn/issues/104), [#106](https://github.com/jiajunma/unipotentrepn/issues/106), [#114](https://github.com/jiajunma/unipotentrepn/issues/114), [#121](https://github.com/jiajunma/unipotentrepn/issues/121), [#126](https://github.com/jiajunma/unipotentrepn/issues/126), [#127](https://github.com/jiajunma/unipotentrepn/issues/127), [#128](https://github.com/jiajunma/unipotentrepn/issues/128), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#136](https://github.com/jiajunma/unipotentrepn/issues/136), [#139](https://github.com/jiajunma/unipotentrepn/issues/139), [#146](https://github.com/jiajunma/unipotentrepn/issues/146), [#147](https://github.com/jiajunma/unipotentrepn/issues/147), [#152](https://github.com/jiajunma/unipotentrepn/issues/152), [#158](https://github.com/jiajunma/unipotentrepn/issues/158), [#166](https://github.com/jiajunma/unipotentrepn/issues/166), [#169](https://github.com/jiajunma/unipotentrepn/issues/169), [#174](https://github.com/jiajunma/unipotentrepn/issues/174), [#177](https://github.com/jiajunma/unipotentrepn/issues/177), [#178](https://github.com/jiajunma/unipotentrepn/issues/178), [#180](https://github.com/jiajunma/unipotentrepn/issues/180), [#187](https://github.com/jiajunma/unipotentrepn/issues/187), [#188](https://github.com/jiajunma/unipotentrepn/issues/188), [#194](https://github.com/jiajunma/unipotentrepn/issues/194), [#199](https://github.com/jiajunma/unipotentrepn/issues/199) |
| MPF | P1 | [#73](https://github.com/jiajunma/unipotentrepn/issues/73) | Construct the continuous determinant square root on positive frames | — |
| MPS | P1 | [#74](https://github.com/jiajunma/unipotentrepn/issues/74) | Realize the metaplectic double cover on the original symplectic group | [#73](https://github.com/jiajunma/unipotentrepn/issues/73) |
| MPB | P1 | [#75](https://github.com/jiajunma/unipotentrepn/issues/75) | Lift the two symplectic block actions to the metaplectic group | [#73](https://github.com/jiajunma/unipotentrepn/issues/73), [#74](https://github.com/jiajunma/unipotentrepn/issues/74) |
| SL2 | P1 | [#81](https://github.com/jiajunma/unipotentrepn/issues/81) | Intertwine arbitrary neutral elements with a prescribed nilpotent similarity | — |
| NST | P1 | [#82](https://github.com/jiajunma/unipotentrepn/issues/82) | Realize the neutral weights of every Jordan diagram on a basis of the given triple | [#81](https://github.com/jiajunma/unipotentrepn/issues/81) |
| DEX | P1 | [#83](https://github.com/jiajunma/unipotentrepn/issues/83) | Construct the classical dual groups and compare their exponential maps in the standard representation | — |
| AEV | P1 | [#84](https://github.com/jiajunma/unipotentrepn/issues/84) | Prove the row parity test from the group-valued neutral and principal exponentials | [#82](https://github.com/jiajunma/unipotentrepn/issues/82), [#83](https://github.com/jiajunma/unipotentrepn/issues/83) |
| DFM | P1 | [#110](https://github.com/jiajunma/unipotentrepn/issues/110) | Realize arbitrary bilinear dual models on compatible classical spaces | [#83](https://github.com/jiajunma/unipotentrepn/issues/83) |
| DTR | P1 | [#111](https://github.com/jiajunma/unipotentrepn/issues/111) | Complete every nilpotent in a classical dual Lie algebra to a triple | [#84](https://github.com/jiajunma/unipotentrepn/issues/84), [#110](https://github.com/jiajunma/unipotentrepn/issues/110) |
| DPN | P1 | [#112](https://github.com/jiajunma/unipotentrepn/issues/112) | Construct the principal triple and characterize its orbit by maximal power ranks | [#110](https://github.com/jiajunma/unipotentrepn/issues/110), [#111](https://github.com/jiajunma/unipotentrepn/issues/111) |
| DOR | P1 | [#113](https://github.com/jiajunma/unipotentrepn/issues/113) | Apply the analytic parity criteria to every nilpotent in the dual table | [#84](https://github.com/jiajunma/unipotentrepn/issues/84), [#111](https://github.com/jiajunma/unipotentrepn/issues/111), [#112](https://github.com/jiajunma/unipotentrepn/issues/112) |
| DPS | P1 | [#133](https://github.com/jiajunma/unipotentrepn/issues/133) | Identify the two parity summands of the actual neutral triple | [#82](https://github.com/jiajunma/unipotentrepn/issues/82), [#84](https://github.com/jiajunma/unipotentrepn/issues/84) |
| DCF | P1 | [#134](https://github.com/jiajunma/unipotentrepn/issues/134) | Construct diagonal Cartan frames for integral semisimple elements in all complex dual spaces | [#84](https://github.com/jiajunma/unipotentrepn/issues/84), [#110](https://github.com/jiajunma/unipotentrepn/issues/110) |
| DCW | P1 | [#135](https://github.com/jiajunma/unipotentrepn/issues/135) | Compare actual dual Cartan representatives with the signed Weyl action | [#134](https://github.com/jiajunma/unipotentrepn/issues/134) |
| WD | P1 | [#10](https://github.com/jiajunma/unipotentrepn/issues/10) | Identify analytic parity, dominant weights and split standard spaces | [#75](https://github.com/jiajunma/unipotentrepn/issues/75), [#84](https://github.com/jiajunma/unipotentrepn/issues/84), [#113](https://github.com/jiajunma/unipotentrepn/issues/113), [#133](https://github.com/jiajunma/unipotentrepn/issues/133), [#135](https://github.com/jiajunma/unipotentrepn/issues/135) |
| CF | P1 | [#11](https://github.com/jiajunma/unipotentrepn/issues/11) | Formalize the highest weight lattices and coherent families of Counting 3.1–3.11 | — |
| CP | P1 | [#12](https://github.com/jiajunma/unipotentrepn/issues/12) | Pass from highest weight cells to primitive ideals and orbit bounds | [#11](https://github.com/jiajunma/unipotentrepn/issues/11) |
| CV | P1 | [#13](https://github.com/jiajunma/unipotentrepn/issues/13) | Apply Vogan evaluation, Casian injectivity and weak duality to the real group | [#11](https://github.com/jiajunma/unipotentrepn/issues/11), [#12](https://github.com/jiajunma/unipotentrepn/issues/12) |
| RF | P2 | [#20](https://github.com/jiajunma/unipotentrepn/issues/20) | State the background results on real forms, Arthur packets and canonical quotients | — |
| EE | P2 | [#21](https://github.com/jiajunma/unipotentrepn/issues/21) | Verify the paper examples and the recursive outputs in Lean | — |

## Smooth theta lifts

[Full smooth closure](../../CombUnipotent/Analysis/NativeClosure.lean)
in [#26](https://github.com/jiajunma/unipotentrepn/issues/26) holds for
every normalized classical pair and every finite-length source. The
[descending condition](../../CombUnipotent/Analysis/ThetaLength.lean)
in [#60](https://github.com/jiajunma/unipotentrepn/issues/60) follows
from a uniform trace bound and one convolution detecting all nonzero
algebraic factors. Batches THA–THF and THR are recorded in the
[ledger](VERIFICATION.md). [JAMS 6.12](../../CombUnipotent/Analysis/NativeLift.lean)
applies the result to both inputs of the pairing. The
[Howe work plan](HOWE.md) separates closure from the graph in
[#27](https://github.com/jiajunma/unipotentrepn/issues/27).

For [compact sources](../../CombUnipotent/Howe/CompactIntegral.lean)
the two lift projections have the same kernel. Each such step in
[the actual recursion](../../CombUnipotent/Howe/CompactRow.lean) gives
unitarity and the growth order of Theorem 10.9. See [#170](https://github.com/jiajunma/unipotentrepn/issues/170)
and [#179](https://github.com/jiajunma/unipotentrepn/issues/179) for
the fixed vector test and its first application.

For [one row](../../CombUnipotent/Howe/OneRow.lean) the source
has dimension zero or one and the nonvanishing condition is discharged.
The [oscillator section](../../CombUnipotent/Howe/OneSpace.lean) realizes
both the initial line and the two twists. The orbit bound and cycle
identity of Theorem 10.9 are still needed.

The [full smooth lift](../../CombUnipotent/Howe/FullExact.lean) preserves
right exact sequences. This remains true with the two twists. See
[#184](https://github.com/jiajunma/unipotentrepn/issues/184) for the
maps and [#185](https://github.com/jiajunma/unipotentrepn/issues/185)
for the iterated integral quotient.

[Degree zero](../../CombUnipotent/Howe/VacuumGraph.lean) in
[#105](https://github.com/jiajunma/unipotentrepn/issues/105) gives
continuous multiplicity one for simple sources containing the inverse
compact vacuum character, and the open quotient theorem in that range.
[Evaluation](../../CombUnipotent/Howe/VacuumOpenEquiv.lean) identifies
the two compact character spaces on every nonzero open image.
[The coefficient test](../../CombUnipotent/Howe/VacuumPrescribed.lean)
uses the actual contragredient in JAMS 6.15.

[Canonical comparison](../../CombUnipotent/Analysis/ThetaCompare.lean)
in [#115](https://github.com/jiajunma/unipotentrepn/issues/115)
allows independently prescribed smooth duals and Haar measures.
For a simple source the [positive integral lift](../../CombUnipotent/Analysis/ThetaIntegralHead.lean)
realizes the simple head whenever the quotient is nonzero.
The [normalized metric](../../CombUnipotent/Analysis/ThetaHaarMetric.lean)
and [creation word test](../../CombUnipotent/Analysis/ThetaDiagonal.lean)
apply under JAMS 6.15 on one smooth dual.

The [trace equations](../../CombUnipotent/Howe/TraceFrequency.lean)
for [#118](https://github.com/jiajunma/unipotentrepn/issues/118)
hold for every native finite cover. The coadjoint orbit of any common
real zero approaches zero. The calculation applies to every translated limit.

For [#119](https://github.com/jiajunma/unipotentrepn/issues/119),
[frequency detection](../../CombUnipotent/Howe/TraceScaled.lean) and
[contraction](../../CombUnipotent/Howe/TraceRescaled.lean) now apply to
pointwise limits of normalized scalar window integrals on all native covers.
The [comparison of limit seminorms](../../CombUnipotent/Howe/LimitSeminorm.lean)
and [exclusion on every translate](../../CombUnipotent/Howe/FrequencyExclude.lean)
complete the [polynomial comparison](../../CombUnipotent/Howe/PolynomialBound.lean)
used in [#65](https://github.com/jiajunma/unipotentrepn/issues/65).

## The Rallis decomposition and the independent character question

[JAMS 7.10](../../CombUnipotent/Analysis/NativeRallisTen.lean) applies the proved [closure theorem](../../CombUnipotent/Analysis/NativeClosure.lean) to all scalar sources. The [two vacuum tests](../../CombUnipotent/Analysis/ThetaScalarLift.lean) prove irreducibility of the positive scalar lifts at all signatures in [7.9(e)](../../CombUnipotent/Analysis/NativeRallisAll.lean), including the smaller quaternionic terms ([#93](https://github.com/jiajunma/unipotentrepn/issues/93)). The full [7.9(a)–(d)](../../CombUnipotent/Analysis/NativeRallisComplete.lean) follows from concentration and polynomial division on the compact types. The [doubling comparison](../../CombUnipotent/Analysis/NativeRallisCompleteDoubling.lean) and its [cycle applications](../../CombUnipotent/Analysis/NativeRallisCompleteCycles.lean) use this proof. Issue #37 concerns the separate character argument. [Real bilinear duality](../../CombUnipotent/Howe/RealDuality.lean) holds for every normalized dual signature pair.

| Task | Priority | Issue | Goal | Prerequisites |
|---|---|---|---|---|
| RCH | P1 | [#37](https://github.com/jiajunma/unipotentrepn/issues/37) | Prove character independence on the admissible modules in the Rallis comparison | — |

## External proof obligations for Counting

The names refer to the [continuation and annihilator variety modules](../../CombUnipotent/Annihilator). The verification ledger records the completed scope. A proof of a registered statement should replace the projection in all applications.

| Task | Priority | Issue | Goal | Prerequisites |
|---|---|---|---|---|
| SQ | P1 | [#22](https://github.com/jiajunma/unipotentrepn/issues/22) | Construct a simple quotient of a nonzero finitely generated differentiated module | — |
| INT | P1 | [#23](https://github.com/jiajunma/unipotentrepn/issues/23) | Prove invariance of two-sided ideals under the connected adjoint group | — |
| HCP | P1 | [#24](https://github.com/jiajunma/unipotentrepn/issues/24) | Recover a primitive annihilator for a simple Harish-Chandra pair | [#22](https://github.com/jiajunma/unipotentrepn/issues/22), [#23](https://github.com/jiajunma/unipotentrepn/issues/23) |
| TS | P1 | [#25](https://github.com/jiajunma/unipotentrepn/issues/25) | Compare PBW symbols before and after a finite tensor product | — |
| RLI | P1 | [#153](https://github.com/jiajunma/unipotentrepn/issues/153) | Lift every positive root reflection to the adjoint group and the enveloping algebra | — |
| WST | P1 | [#183](https://github.com/jiajunma/unipotentrepn/issues/183) | Prove the point stabilizer theorem for locally finite systems of reflection hyperplanes | — |
| RG | P1 | [#28](https://github.com/jiajunma/unipotentrepn/issues/28) | Prove the Weyl stabilizer and regular direction facts for reductive flags | [#43](https://github.com/jiajunma/unipotentrepn/issues/43), [#153](https://github.com/jiajunma/unipotentrepn/issues/153), [#183](https://github.com/jiajunma/unipotentrepn/issues/183) |
| CTR | P1 | [#29](https://github.com/jiajunma/unipotentrepn/issues/29) | Prove the Harish-Chandra centre theorem in Verma normalization | [#28](https://github.com/jiajunma/unipotentrepn/issues/28) |
| WCI | P1 | [#30](https://github.com/jiajunma/unipotentrepn/issues/30) | Prove Weyl invariance of finite tensor weight multisets | — |
| DWM | P1 | [#155](https://github.com/jiajunma/unipotentrepn/issues/155) | Construct the finite simple modules of dominant integral highest weight on reductive flags | — |
| OSC | P1 | [#31](https://github.com/jiajunma/unipotentrepn/issues/31) | Write distinct Weyl orbit sums as virtual finite characters | [#30](https://github.com/jiajunma/unipotentrepn/issues/30), [#28](https://github.com/jiajunma/unipotentrepn/issues/28), [#155](https://github.com/jiajunma/unipotentrepn/issues/155) |
| HEX | P1 | [#32](https://github.com/jiajunma/unipotentrepn/issues/32) | Realize the finite length highest weight category and its Verma quotients | — |
| TEX | P1 | [#33](https://github.com/jiajunma/unipotentrepn/issues/33) | Realize finite tensors and the character algebra action on highest weight classes | [#32](https://github.com/jiajunma/unipotentrepn/issues/32), [#30](https://github.com/jiajunma/unipotentrepn/issues/30) |
| HCL | P1 | [#34](https://github.com/jiajunma/unipotentrepn/issues/34) | Classify simple highest weight modules with their normalized characters | [#32](https://github.com/jiajunma/unipotentrepn/issues/32), [#29](https://github.com/jiajunma/unipotentrepn/issues/29) |
| TRI | P1 | [#35](https://github.com/jiajunma/unipotentrepn/issues/35) | Prove unitriangularity of Verma composition multiplicities in regular blocks | [#34](https://github.com/jiajunma/unipotentrepn/issues/34) |
| VTF | P1 | [#36](https://github.com/jiajunma/unipotentrepn/issues/36) | Prove the Verma tensor filtration identity on simple classes | [#32](https://github.com/jiajunma/unipotentrepn/issues/32), [#33](https://github.com/jiajunma/unipotentrepn/issues/33) |
| VTEST | P1 | [#38](https://github.com/jiajunma/unipotentrepn/issues/38) | Transfer identities of tensor and central projection operators from a dominant Verma module | [#29](https://github.com/jiajunma/unipotentrepn/issues/29), [#33](https://github.com/jiajunma/unipotentrepn/issues/33), [#34](https://github.com/jiajunma/unipotentrepn/issues/34) |
| CWG | P1 | [#40](https://github.com/jiajunma/unipotentrepn/issues/40) | Prove Casselman–Wallach globalization for the real setting of Counting | — |
| FREAL | P1 | [#41](https://github.com/jiajunma/unipotentrepn/issues/41) | Construct the real simple labels and prove finiteness in each infinitesimal character | — |
| RTEX | P1 | [#42](https://github.com/jiajunma/unipotentrepn/issues/42) | Realize the analytic character action on real Harish-Chandra classes | [#41](https://github.com/jiajunma/unipotentrepn/issues/41), [#30](https://github.com/jiajunma/unipotentrepn/issues/30) |
| ATC | P1 | [#122](https://github.com/jiajunma/unipotentrepn/issues/122) | Prove the ambient trace criterion for solvable Lie subalgebras | — |
| BSD | P1 | [#123](https://github.com/jiajunma/unipotentrepn/issues/123) | Detect the sign of every nonzero adjoint weight in a maximal solvable subalgebra | [#122](https://github.com/jiajunma/unipotentrepn/issues/122) |
| RIM | P1 | [#43](https://github.com/jiajunma/unipotentrepn/issues/43) | Prove closure of the flag root set under Weyl reflections | [#123](https://github.com/jiajunma/unipotentrepn/issues/123) |
| LNK | P1 | [#44](https://github.com/jiajunma/unipotentrepn/issues/44) | Locate all Verma constituents in the same root lattice coset | [#32](https://github.com/jiajunma/unipotentrepn/issues/32) |
| RTRANS | P1 | [#45](https://github.com/jiajunma/unipotentrepn/issues/45) | Compare direct Verma multiplicities at regular dominant translates | [#34](https://github.com/jiajunma/unipotentrepn/issues/34), [#36](https://github.com/jiajunma/unipotentrepn/issues/36) |
| SCMP | P1 | [#46](https://github.com/jiajunma/unipotentrepn/issues/46) | Compare regular integral and shifted components of the direct Verma matrix | [#34](https://github.com/jiajunma/unipotentrepn/issues/34) |
| WLIFT | P1 | [#47](https://github.com/jiajunma/unipotentrepn/issues/47) | Choose the unique surviving Weyl label above a dominant singular point | [#28](https://github.com/jiajunma/unipotentrepn/issues/28), [#43](https://github.com/jiajunma/unipotentrepn/issues/43) |
| WCOL | P1 | [#48](https://github.com/jiajunma/unipotentrepn/issues/48) | Prove the surviving-column formula for singular Verma multiplicities | [#45](https://github.com/jiajunma/unipotentrepn/issues/45), [#47](https://github.com/jiajunma/unipotentrepn/issues/47) |
| TYIM | P1 | [#67](https://github.com/jiajunma/unipotentrepn/issues/67) | Identify the imaginary Weyl character on type A marked involutions | — |
| GENS | P1 | [#68](https://github.com/jiajunma/unipotentrepn/issues/68) | Generate the full Weyl group by the simple positive roots | [#28](https://github.com/jiajunma/unipotentrepn/issues/28), [#43](https://github.com/jiajunma/unipotentrepn/issues/43) |
| RONE | P1 | [#69](https://github.com/jiajunma/unipotentrepn/issues/69) | Construct the rank one localized two-term complexes in the highest weight category | [#32](https://github.com/jiajunma/unipotentrepn/issues/32), [#153](https://github.com/jiajunma/unipotentrepn/issues/153) |
| TADD | P1 | [#70](https://github.com/jiajunma/unipotentrepn/issues/70) | Prove additivity of the rank one Euler class along a Verma filtration by simples | [#69](https://github.com/jiajunma/unipotentrepn/issues/69) |
| TVCH | P1 | [#71](https://github.com/jiajunma/unipotentrepn/issues/71) | Compute the twisted Verma character after localization at one root | [#69](https://github.com/jiajunma/unipotentrepn/issues/69) |
| DUF | P1 | [#72](https://github.com/jiajunma/unipotentrepn/issues/72) | Prove the highest weight realization of primitive ideals over a character | [#34](https://github.com/jiajunma/unipotentrepn/issues/34) |
| TOPV | P1 | [#85](https://github.com/jiajunma/unipotentrepn/issues/85) | Isolate a regular dominant head in the Verma composition matrix | [#34](https://github.com/jiajunma/unipotentrepn/issues/34), [#44](https://github.com/jiajunma/unipotentrepn/issues/44) |
| BGH | P1 | [#86](https://github.com/jiajunma/unipotentrepn/issues/86) | Split projected tensor actions on the highest weight block by common matrices | [#34](https://github.com/jiajunma/unipotentrepn/issues/34), [#36](https://github.com/jiajunma/unipotentrepn/issues/36) |
| BGR | P1 | [#87](https://github.com/jiajunma/unipotentrepn/issues/87) | Use the same projected tensor summands on highest weight and Harish-Chandra modules | [#86](https://github.com/jiajunma/unipotentrepn/issues/86), [#42](https://github.com/jiajunma/unipotentrepn/issues/42) |
| DJA | P1 | [#99](https://github.com/jiajunma/unipotentrepn/issues/99) | Generate the annihilator of a Verma module by its central character | [#29](https://github.com/jiajunma/unipotentrepn/issues/29), [#32](https://github.com/jiajunma/unipotentrepn/issues/32) |
| DJE | P1 | [#100](https://github.com/jiajunma/unipotentrepn/issues/100) | Realize all adjoint finite endomorphisms of ordinary Verma modules | [#32](https://github.com/jiajunma/unipotentrepn/issues/32) |
| TFV | P1 | [#101](https://github.com/jiajunma/unipotentrepn/issues/101) | Construct the actual Verma filtration of a tensor product | [#32](https://github.com/jiajunma/unipotentrepn/issues/32) |
| EXF | P1 | [#102](https://github.com/jiajunma/unipotentrepn/issues/102) | Find a finite tensor with one weight contributing to translation onto a wall | [#28](https://github.com/jiajunma/unipotentrepn/issues/28), [#29](https://github.com/jiajunma/unipotentrepn/issues/29) |
| GIN | P1 | [#140](https://github.com/jiajunma/unipotentrepn/issues/140) | Obtain one nilpotent coadjoint orbit from a primitive central quotient | [#29](https://github.com/jiajunma/unipotentrepn/issues/29) |
| LSL | P1 | [#141](https://github.com/jiajunma/unipotentrepn/issues/141) | Establish dimension and separation for the orbital slices of a reductive flag | — |
| CYG | P1 | [#142](https://github.com/jiajunma/unipotentrepn/issues/142) | Bound the size of a cyclic filtration by the dimension of its graded support | — |
| LOW | P1 | [#143](https://github.com/jiajunma/unipotentrepn/issues/143) | Span a highest weight cyclic module by words in the negative root directions | — |
| AHT | P1 | [#144](https://github.com/jiajunma/unipotentrepn/issues/144) | Bound iterated commutators with negative roots linearly in the PBW degree | — |
| VPB | P1 | [#157](https://github.com/jiajunma/unipotentrepn/issues/157) | Construct a weight basis of negative monomials in each ordinary Verma module | — |
| HIL | P1 | [#175](https://github.com/jiajunma/unipotentrepn/issues/175) | Compute the first numerator term from the top components of a cyclic support | [#157](https://github.com/jiajunma/unipotentrepn/issues/157) |
| HOT | P1 | [#176](https://github.com/jiajunma/unipotentrepn/issues/176) | Establish the polynomial Springer realization for the orbital multidegrees | [#141](https://github.com/jiajunma/unipotentrepn/issues/141) |

## Real Howe duality

The [compact layers](../../CombUnipotent/Howe/Harmonics.lean) and
[strict projections](../../CombUnipotent/Howe/ClosedImages.lean) give
[bilinear duality](../../CombUnipotent/Howe/RealDuality.lean) for every
normalized pair. The [simple head](../../CombUnipotent/Howe/Consequences.lean)
of a nonzero full lift uses [#26](https://github.com/jiajunma/unipotentrepn/issues/26).
See [the real catalogs](../../CombUnipotent/Howe/RealCatalog.lean)
and [the joint assertion for the histories](../../CombUnipotent/Howe/History.lean).

| Task | Priority | Issue | Goal | Prerequisites |
|---|---|---|---|---|
| TLD | P1 | [#60](https://github.com/jiajunma/unipotentrepn/issues/60) | Prove the descending chain condition for admissible finitely generated smooth modules on the classical covers | — |
| HMO | P1 | [#61](https://github.com/jiajunma/unipotentrepn/issues/61) | Prove the polar moment argument for compact polynomial invariants | — |
| HCLM | P1 | [#62](https://github.com/jiajunma/unipotentrepn/issues/62) | Compute the compact commutants and pure quadratic directions in an adapted pair | [#7](https://github.com/jiajunma/unipotentrepn/issues/7) |
| HFK | P1 | [#63](https://github.com/jiajunma/unipotentrepn/issues/63) | Identify the two triangular intertwiner formulas for finite oscillator grades | [#61](https://github.com/jiajunma/unipotentrepn/issues/61), [#62](https://github.com/jiajunma/unipotentrepn/issues/62) |
| HCO | P1 | [#64](https://github.com/jiajunma/unipotentrepn/issues/64) | Prove two-sided generation in the first surviving oscillator grade | [#7](https://github.com/jiajunma/unipotentrepn/issues/7), [#63](https://github.com/jiajunma/unipotentrepn/issues/63) |
| HBN | P1 | [#116](https://github.com/jiajunma/unipotentrepn/issues/116) | Control seminorms at a fixed derivative bound in the real smooth category | [#26](https://github.com/jiajunma/unipotentrepn/issues/26) |
| HLI | P1 | [#117](https://github.com/jiajunma/unipotentrepn/issues/117) | Construct the rescaled test operators on the real classical covers | [#7](https://github.com/jiajunma/unipotentrepn/issues/7), [#26](https://github.com/jiajunma/unipotentrepn/issues/26) |
| HCE | P1 | [#118](https://github.com/jiajunma/unipotentrepn/issues/118) | Control the real characteristic covectors using invariant differential operators | [#117](https://github.com/jiajunma/unipotentrepn/issues/117) |
| HFR | P1 | [#119](https://github.com/jiajunma/unipotentrepn/issues/119) | Exclude slow comparison by localization of the limiting seminorms | [#116](https://github.com/jiajunma/unipotentrepn/issues/116), [#117](https://github.com/jiajunma/unipotentrepn/issues/117), [#118](https://github.com/jiajunma/unipotentrepn/issues/118) |
| HDY | P1 | [#120](https://github.com/jiajunma/unipotentrepn/issues/120) | Recover the Fréchet topology from polynomial derivative bounds | [#117](https://github.com/jiajunma/unipotentrepn/issues/117), [#119](https://github.com/jiajunma/unipotentrepn/issues/119) |
| HSP | P1 | [#65](https://github.com/jiajunma/unipotentrepn/issues/65) | Prove strictness of the projections needed by the smooth Howe graph | [#120](https://github.com/jiajunma/unipotentrepn/issues/120) |
| HQT | P1 | [#66](https://github.com/jiajunma/unipotentrepn/issues/66) | Apply the open quotient comparison to the smooth tower and the positive quotient | [#7](https://github.com/jiajunma/unipotentrepn/issues/7) |
| HTW | P1 | [#145](https://github.com/jiajunma/unipotentrepn/issues/145) | Construct the smooth theta tower with faithful labels for all classical covers | [#26](https://github.com/jiajunma/unipotentrepn/issues/26), [#66](https://github.com/jiajunma/unipotentrepn/issues/66), [#65](https://github.com/jiajunma/unipotentrepn/issues/65) |
| HPM | P1 | [#181](https://github.com/jiajunma/unipotentrepn/issues/181) | Prove the paired quotient form of real Howe duality on the completed tensor product | [#26](https://github.com/jiajunma/unipotentrepn/issues/26), [#64](https://github.com/jiajunma/unipotentrepn/issues/64), [#65](https://github.com/jiajunma/unipotentrepn/issues/65), [#27](https://github.com/jiajunma/unipotentrepn/issues/27) |
| HPI | P1 | [#186](https://github.com/jiajunma/unipotentrepn/issues/186) | Recover paired oscillator maps from invariant bilinear maps for a given smooth dual | [#26](https://github.com/jiajunma/unipotentrepn/issues/26), [#65](https://github.com/jiajunma/unipotentrepn/issues/65), [#181](https://github.com/jiajunma/unipotentrepn/issues/181) |
| HIC | P1 | [#173](https://github.com/jiajunma/unipotentrepn/issues/173) | Prove Przebinda’s central character transfer on the real oscillator rows of JAMS 10.7 | [#7](https://github.com/jiajunma/unipotentrepn/issues/7) |
| HTR | P1 | [#154](https://github.com/jiajunma/unipotentrepn/issues/154) | Realize the six smooth recursions of JAMS (3.16) on the actual groups | [#145](https://github.com/jiajunma/unipotentrepn/issues/145) |
| HCS | P1 | [#170](https://github.com/jiajunma/unipotentrepn/issues/170) | Identify the full and integral smooth theta lifts for compact sources | [#154](https://github.com/jiajunma/unipotentrepn/issues/154) |
| HTO | P1 | [#179](https://github.com/jiajunma/unipotentrepn/issues/179) | Prove nonvanishing, unitarity, decay and simplicity of the one-row smooth theta lifts | [#170](https://github.com/jiajunma/unipotentrepn/issues/170) |
| HEQ | P1 | [#184](https://github.com/jiajunma/unipotentrepn/issues/184) | Prove right exactness of the full smooth theta lift on the real covers | [#179](https://github.com/jiajunma/unipotentrepn/issues/179) |
| HIQ | P1 | [#185](https://github.com/jiajunma/unipotentrepn/issues/185) | Construct positive integral quotients along the actual smooth theta tower | [#184](https://github.com/jiajunma/unipotentrepn/issues/184) |
| HIT | P1 | [#197](https://github.com/jiajunma/unipotentrepn/issues/197) | Construct the smooth transpose and induced maps of integral theta lifts | [#185](https://github.com/jiajunma/unipotentrepn/issues/185) |
| HST | P1 | [#198](https://github.com/jiajunma/unipotentrepn/issues/198) | Establish compact Sobolev topology for the unitary sources and integral theta quotients | [#197](https://github.com/jiajunma/unipotentrepn/issues/197) |
| ACO | P1 | [#39](https://github.com/jiajunma/unipotentrepn/issues/39) | Prove the closure order for full classical nilpotent orbits | [#51](https://github.com/jiajunma/unipotentrepn/issues/51), [#52](https://github.com/jiajunma/unipotentrepn/issues/52) |
| ACG | P1 | [#51](https://github.com/jiajunma/unipotentrepn/issues/51) | Port the classical dominance covers and prove generation by five row moves | — |
| ACD | P1 | [#52](https://github.com/jiajunma/unipotentrepn/issues/52) | Realize the five classical row changes by skew nilpotent specializations | — |
| TYDEL | P1 | [#79](https://github.com/jiajunma/unipotentrepn/issues/79) | Compute the type A imaginary root shift and the corrected coset tests | — |
| TYTOR | P1 | [#80](https://github.com/jiajunma/unipotentrepn/issues/80) | Identify the full type A character families on the ordinary Cartan tori | [#79](https://github.com/jiajunma/unipotentrepn/issues/79) |
| ACV | P1 | [#49](https://github.com/jiajunma/unipotentrepn/issues/49) | Compare the PBW annihilator variety with the good filtration bound | [#149](https://github.com/jiajunma/unipotentrepn/issues/149), [#150](https://github.com/jiajunma/unipotentrepn/issues/150), [#151](https://github.com/jiajunma/unipotentrepn/issues/151), [#39](https://github.com/jiajunma/unipotentrepn/issues/39) |
| ACL | P1 | [#50](https://github.com/jiajunma/unipotentrepn/issues/50) | Prove finite length for the full algebraic Fock quotient | — |
| ACE | P1 | [#53](https://github.com/jiajunma/unipotentrepn/issues/53) | Prove invariant evaluation on every affine homogeneous space of a classical compact cover | [#103](https://github.com/jiajunma/unipotentrepn/issues/103) |
| ACT | P1 | [#54](https://github.com/jiajunma/unipotentrepn/issues/54) | Prove the smooth reduced fibre criterion by exactness in the middle | — |
| ACF | P1 | [#55](https://github.com/jiajunma/unipotentrepn/issues/55) | Lift every good filtration to the full algebraic quotient and identify each graded arrow | — |
| ACK | P1 | [#124](https://github.com/jiajunma/unipotentrepn/issues/124) | Prove exactness of the twisted joint-kernel quotient on every regular stabilizer representation | [#53](https://github.com/jiajunma/unipotentrepn/issues/53) |
| ACQ | P1 | [#125](https://github.com/jiajunma/unipotentrepn/issues/125) | Descend the regular quotient action along each joint stabilizer projection | [#53](https://github.com/jiajunma/unipotentrepn/issues/53), [#103](https://github.com/jiajunma/unipotentrepn/issues/103), [#108](https://github.com/jiajunma/unipotentrepn/issues/108), [#109](https://github.com/jiajunma/unipotentrepn/issues/109) |
| ACB | P1 | [#56](https://github.com/jiajunma/unipotentrepn/issues/56) | Identify the full stabilizer lift on arbitrary equivariant source layers | [#8](https://github.com/jiajunma/unipotentrepn/issues/8), [#124](https://github.com/jiajunma/unipotentrepn/issues/124), [#125](https://github.com/jiajunma/unipotentrepn/issues/125) |
| ACU | P1 | [#57](https://github.com/jiajunma/unipotentrepn/issues/57) | Deduce the regular algebraic bound and identify the two kinds of cycle loss | [#39](https://github.com/jiajunma/unipotentrepn/issues/39), [#49](https://github.com/jiajunma/unipotentrepn/issues/49), [#50](https://github.com/jiajunma/unipotentrepn/issues/50), [#55](https://github.com/jiajunma/unipotentrepn/issues/55) |
| ACS | P1 | [#58](https://github.com/jiajunma/unipotentrepn/issues/58) | Recover both full cycle equalities from the weak second lift identity | — |
| ACI | P1 | [#59](https://github.com/jiajunma/unipotentrepn/issues/59) | Prove independence of the algebraic cycle from the good filtration | — |
| ACR | P1 | [#137](https://github.com/jiajunma/unipotentrepn/issues/137) | Prove additivity, reduction and filtration independence for cycles with both central characters | [#59](https://github.com/jiajunma/unipotentrepn/issues/59) |
| ACM | P1 | [#138](https://github.com/jiajunma/unipotentrepn/issues/138) | Compare the actual commutative lift and the good filtration bound on arbitrary central characters | [#56](https://github.com/jiajunma/unipotentrepn/issues/56), [#137](https://github.com/jiajunma/unipotentrepn/issues/137), [#55](https://github.com/jiajunma/unipotentrepn/issues/55), [#53](https://github.com/jiajunma/unipotentrepn/issues/53) |
| ACX | P1 | [#149](https://github.com/jiajunma/unipotentrepn/issues/149) | Induce good filtrations through exact Harish-Chandra sequences and add their cycles | [#137](https://github.com/jiajunma/unipotentrepn/issues/137) |
| ACP | P1 | [#150](https://github.com/jiajunma/unipotentrepn/issues/150) | Send the symbol support of every good filtration into the PBW annihilator variety | [#171](https://github.com/jiajunma/unipotentrepn/issues/171), [#149](https://github.com/jiajunma/unipotentrepn/issues/149) |
| ACY | P1 | [#151](https://github.com/jiajunma/unipotentrepn/issues/151) | Meet the dense annihilator orbit on the slice for an irreducible classical module | [#150](https://github.com/jiajunma/unipotentrepn/issues/150), [#190](https://github.com/jiajunma/unipotentrepn/issues/190), [#191](https://github.com/jiajunma/unipotentrepn/issues/191), [#192](https://github.com/jiajunma/unipotentrepn/issues/192) |
| ACJ | P1 | [#156](https://github.com/jiajunma/unipotentrepn/issues/156) | Apply the commutative comparison to the algebraic orbit bundles with complex coefficients | [#138](https://github.com/jiajunma/unipotentrepn/issues/138), [#131](https://github.com/jiajunma/unipotentrepn/issues/131) |
| ACA | P1 | [#171](https://github.com/jiajunma/unipotentrepn/issues/171) | Compare JAMS Definition 8.1 with modules on the actual affine slice | [#137](https://github.com/jiajunma/unipotentrepn/issues/137) |
| ACN | P1 | [#189](https://github.com/jiajunma/unipotentrepn/issues/189) | Control annihilator ideals under all components of a classical isometry group | [#22](https://github.com/jiajunma/unipotentrepn/issues/22), [#23](https://github.com/jiajunma/unipotentrepn/issues/23) |
| ACZ | P1 | [#190](https://github.com/jiajunma/unipotentrepn/issues/190) | Find a full Jordan stratum of maximal dimension for the annihilator of a simple classical pair | [#189](https://github.com/jiajunma/unipotentrepn/issues/189), [#140](https://github.com/jiajunma/unipotentrepn/issues/140) |
| ACW | P1 | [#191](https://github.com/jiajunma/unipotentrepn/issues/191) | Bound PBW annihilator dimension by twice the symbol dimension on every good filtration | [#150](https://github.com/jiajunma/unipotentrepn/issues/150), [#142](https://github.com/jiajunma/unipotentrepn/issues/142) |
| ACH | P1 | [#192](https://github.com/jiajunma/unipotentrepn/issues/192) | Prove the strict half-dimension bound on the Cartan slice of a nilpotent boundary | [#39](https://github.com/jiajunma/unipotentrepn/issues/39) |
| TYCOV | P1 | [#90](https://github.com/jiajunma/unipotentrepn/issues/90) | Classify genuine families on the determinant covers of type A Cartan tori | [#80](https://github.com/jiajunma/unipotentrepn/issues/80) |
| TYCROSS | P1 | [#92](https://github.com/jiajunma/unipotentrepn/issues/92) | Compute the type A cross action on ordinary and genuine torus characters | [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90) |
| TYDIAG | P1 | [#96](https://github.com/jiajunma/unipotentrepn/issues/96) | Identify numbered type A Cartan tori inside the actual standard matrix groups | [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90) |
| TYTRANS | P1 | [#98](https://github.com/jiajunma/unipotentrepn/issues/98) | Classify the permutations between adapted type A Cartan frames | [#96](https://github.com/jiajunma/unipotentrepn/issues/96) |
| TYNORM | P1 | [#104](https://github.com/jiajunma/unipotentrepn/issues/104) | Recover type A eigenline permutations and the real Weyl group from the matrix normalizer | [#98](https://github.com/jiajunma/unipotentrepn/issues/98) |
| TYFRAME | P1 | [#106](https://github.com/jiajunma/unipotentrepn/issues/106) | Realize all adapted type A frames and classify their line subgroups up to conjugacy | [#104](https://github.com/jiajunma/unipotentrepn/issues/104) |
| TYGLC | P1 | [#114](https://github.com/jiajunma/unipotentrepn/issues/114) | Diagonalize every complex Cartan subalgebra of the type A endomorphism algebra | [#96](https://github.com/jiajunma/unipotentrepn/issues/96) |
| TYCX | P1 | [#121](https://github.com/jiajunma/unipotentrepn/issues/121) | Compare real and complex Cartan subalgebras by complexification | [#114](https://github.com/jiajunma/unipotentrepn/issues/114) |
| TYFORMS | P1 | [#126](https://github.com/jiajunma/unipotentrepn/issues/126) | Construct the real Lie algebras of the type A standard spaces and compare their complexifications | [#121](https://github.com/jiajunma/unipotentrepn/issues/121) |
| TYRC | P1 | [#127](https://github.com/jiajunma/unipotentrepn/issues/127) | Exhaust the type A Cartan centralizers by adapted bases in every real form | [#106](https://github.com/jiajunma/unipotentrepn/issues/106), [#114](https://github.com/jiajunma/unipotentrepn/issues/114), [#121](https://github.com/jiajunma/unipotentrepn/issues/121), [#126](https://github.com/jiajunma/unipotentrepn/issues/126) |
| TYBOREL | P1 | [#128](https://github.com/jiajunma/unipotentrepn/issues/128) | Classify the Borel subalgebras containing a type A Cartan and compute their abelianizations | [#114](https://github.com/jiajunma/unipotentrepn/issues/114) |
| TYROOT | P1 | [#130](https://github.com/jiajunma/unipotentrepn/issues/130) | Identify the type A roots, positive systems and the abstract Cartan maps from the actual Borels | [#114](https://github.com/jiajunma/unipotentrepn/issues/114), [#128](https://github.com/jiajunma/unipotentrepn/issues/128) |
| TYWEYL | P1 | [#136](https://github.com/jiajunma/unipotentrepn/issues/136) | Compute the full and integral Weyl actions on the type A weight lattice | [#79](https://github.com/jiajunma/unipotentrepn/issues/79), [#130](https://github.com/jiajunma/unipotentrepn/issues/130) |
| TYFAMILY | P1 | [#139](https://github.com/jiajunma/unipotentrepn/issues/139) | Transport type A character families under changes of numbered lines | [#79](https://github.com/jiajunma/unipotentrepn/issues/79), [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#92](https://github.com/jiajunma/unipotentrepn/issues/92), [#98](https://github.com/jiajunma/unipotentrepn/issues/98) |
| TYLQUOT | P1 | [#146](https://github.com/jiajunma/unipotentrepn/issues/146) | Classify the real and quaternionic type A matrix parameter quotients and their cross actions | [#67](https://github.com/jiajunma/unipotentrepn/issues/67), [#92](https://github.com/jiajunma/unipotentrepn/issues/92), [#104](https://github.com/jiajunma/unipotentrepn/issues/104), [#127](https://github.com/jiajunma/unipotentrepn/issues/127), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#139](https://github.com/jiajunma/unipotentrepn/issues/139) |
| TYUQUOT | P1 | [#147](https://github.com/jiajunma/unipotentrepn/issues/147) | Classify the unitary type A matrix parameter quotients on both sheets | [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#104](https://github.com/jiajunma/unipotentrepn/issues/104), [#127](https://github.com/jiajunma/unipotentrepn/issues/127), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#139](https://github.com/jiajunma/unipotentrepn/issues/139), [#146](https://github.com/jiajunma/unipotentrepn/issues/146) |
| TYCT | P1 | [#152](https://github.com/jiajunma/unipotentrepn/issues/152) | Identify the unique maximal compact subgroups of the type A line tori and their complexified Lie algebras | [#67](https://github.com/jiajunma/unipotentrepn/issues/67), [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90) |
| TYMTO | P1 | [#158](https://github.com/jiajunma/unipotentrepn/issues/158) | Transfer the maximal compact tori to the matrix line centralizers | [#96](https://github.com/jiajunma/unipotentrepn/issues/96), [#127](https://github.com/jiajunma/unipotentrepn/issues/127), [#152](https://github.com/jiajunma/unipotentrepn/issues/152) |
| TYORBIT | P1 | [#166](https://github.com/jiajunma/unipotentrepn/issues/166) | Evaluate the induced orbit sums on the four type A matrix parameter quotients | [#67](https://github.com/jiajunma/unipotentrepn/issues/67), [#136](https://github.com/jiajunma/unipotentrepn/issues/136), [#146](https://github.com/jiajunma/unipotentrepn/issues/146), [#147](https://github.com/jiajunma/unipotentrepn/issues/147) |
| TYTANG | P1 | [#169](https://github.com/jiajunma/unipotentrepn/issues/169) | Compute the compact Cartan Lie algebras from actual matrix curves in type A | [#114](https://github.com/jiajunma/unipotentrepn/issues/114), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#152](https://github.com/jiajunma/unipotentrepn/issues/152), [#158](https://github.com/jiajunma/unipotentrepn/issues/158) |
| TYBND | P1 | [#174](https://github.com/jiajunma/unipotentrepn/issues/174) | Exclude expanding real velocities from compact matrix subgroups in type A | [#121](https://github.com/jiajunma/unipotentrepn/issues/121), [#126](https://github.com/jiajunma/unipotentrepn/issues/126), [#158](https://github.com/jiajunma/unipotentrepn/issues/158), [#169](https://github.com/jiajunma/unipotentrepn/issues/169) |
| TYBLOCK | P1 | [#177](https://github.com/jiajunma/unipotentrepn/issues/177) | Construct compact two-plane subgroups for the quaternionic and definite unitary root pairs | [#98](https://github.com/jiajunma/unipotentrepn/issues/98), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#147](https://github.com/jiajunma/unipotentrepn/issues/147), [#158](https://github.com/jiajunma/unipotentrepn/issues/158), [#169](https://github.com/jiajunma/unipotentrepn/issues/169) |
| TYIRR | P1 | [#178](https://github.com/jiajunma/unipotentrepn/issues/178) | Classify finite-dimensional irreducible representations of the type A matrix Cartans by scalars | [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#96](https://github.com/jiajunma/unipotentrepn/issues/96), [#127](https://github.com/jiajunma/unipotentrepn/issues/127) |
| TYREG | P1 | [#180](https://github.com/jiajunma/unipotentrepn/issues/180) | Prove regularity and polynomial bounds for type A Cartan characters of a prescribed weight | [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#158](https://github.com/jiajunma/unipotentrepn/issues/158) |
| TYCLASS | P1 | [#187](https://github.com/jiajunma/unipotentrepn/issues/187) | Determine compact imaginary roots from opposite matrix root spaces in every type A group | [#126](https://github.com/jiajunma/unipotentrepn/issues/126), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#169](https://github.com/jiajunma/unipotentrepn/issues/169), [#174](https://github.com/jiajunma/unipotentrepn/issues/174), [#177](https://github.com/jiajunma/unipotentrepn/issues/177) |
| TYRSUM | P1 | [#188](https://github.com/jiajunma/unipotentrepn/issues/188) | Recover the doubled weight shift from the two sums of actual positive roots in Counting (4.2) | [#79](https://github.com/jiajunma/unipotentrepn/issues/79), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#169](https://github.com/jiajunma/unipotentrepn/issues/169) |
| TYADM | P1 | [#194](https://github.com/jiajunma/unipotentrepn/issues/194) | Deduce finite dimension for simple admissible actions of the commutative Cartans in Counting §4.1 | [#178](https://github.com/jiajunma/unipotentrepn/issues/178) |
| TYDCHAR | P1 | [#199](https://github.com/jiajunma/unipotentrepn/issues/199) | Construct the unique Cartan differential of each continuous character on ordinary and lifted type A tori | [#80](https://github.com/jiajunma/unipotentrepn/issues/80), [#90](https://github.com/jiajunma/unipotentrepn/issues/90), [#130](https://github.com/jiajunma/unipotentrepn/issues/130), [#169](https://github.com/jiajunma/unipotentrepn/issues/169), [#178](https://github.com/jiajunma/unipotentrepn/issues/178) |
