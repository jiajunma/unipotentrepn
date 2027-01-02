# Verification ledger

Read this page before submitting a proof check. The [concordance](entries.tsv)
records the mathematical scope of each paper entry. The [issue index](issues.md)
records priorities and dependencies. The [replay ledger](replays.tsv) records
the exact Lean declarations admitted to completed verification batches. These
are three different measures of progress.

## Work status

| Issue | State | Verified scope and outstanding work |
|---|---|---|
| [#334](https://github.com/jiajunma/unipotentrepn/issues/334) | Shared migration checked | [Quotient towers](../../CombUnipotent/Theory/TowerFromPairs.lean) supply closure, source separation and length on the stated models. The tower set and its four fields are gone. The older application still needs its original smooth categories and pairs (#317). See #315 for the packet on the normalized smooth tower. |
| [#315](https://github.com/jiajunma/unipotentrepn/issues/315) | Deductions checked | [Recovery and exhaustion](../../CombUnipotent/Howe/SmoothClassification.lean) use smooth source uniqueness and the corrected labels. The row identities, packet presentation, finiteness and upper bound are explicit hypotheses. The full paper conclusions remain open in #19. |
| [#351](https://github.com/jiajunma/unipotentrepn/issues/351) | Selected row checked | [Open joint duality](../../CombUnipotent/Howe/SelectedRow.lean) follows at the prescribed entry from the previous series and its cycle assignment. The shared joint field is gone. Central transfer, primitive ideals and character action remain separate. |
| [#374](https://github.com/jiajunma/unipotentrepn/issues/374) | Ambient case proved | [The two ambient theorems](../../CombUnipotent/Howe/Ambient.lean) apply to every phased diagram. Neither uses a pair registration. Character independence and general smooth length are separate inputs. |
| [#365](https://github.com/jiajunma/unipotentrepn/issues/365) | Actual scalar tests proved | [Upper and lower families](../../CombUnipotent/Howe/ScalarFamilies.lean) and [the test criterion](../../CombUnipotent/Howe/ScalarFamilyTests.lean) replace the oscillator registration. Ordinary finiteness on a general appearing problem has its own scope. |
| [#389](https://github.com/jiajunma/unipotentrepn/issues/389) | Real pair comparisons proved | [Real coordinates](../../CombUnipotent/Howe/RealModel.lean), [transport](../../CombUnipotent/Howe/RealTransport.lean) and [catalog specialization](../../CombUnipotent/Howe/RealCatalog.lean) give duality and closure without a local instance. A general catalog must identify its smooth categories. |
| [#391](https://github.com/jiajunma/unipotentrepn/issues/391) | Real pairs used directly | [Actual quotient tower](../../CombUnipotent/Theory/GoodCoinvariantScoped.lean) and [source recovery](../../CombUnipotent/Theory/TowerFromPairs.lean) use the real model comparison. The two Howe fields and the registry of pairs are retired. |
| [#436](https://github.com/jiajunma/unipotentrepn/issues/436) | Series in the original atlas | [Real charts](../../CombUnipotent/Howe/RealLength.lean) transport finite length. [Catalog series](../../CombUnipotent/Howe/ChartLength.lean) are proved on valid signatures with the smooth object comparison explicit. |
| [#439](https://github.com/jiajunma/unipotentrepn/issues/439) | Finite length on the native groups | [Full covers](../../CombUnipotent/Howe/CharacterSeries.lean), valid catalog signatures and the [orthogonal determinant kernel](../../CombUnipotent/Howe/CharacterSpecial.lean), including the empty stage. The [oriented quotient](../../CombUnipotent/Howe/CharacterHalf.lean) needs only representative membership and subobject closure in the reading, given the smooth atlas comparison. Trace and model comparisons are explicit. |
| [#527](https://github.com/jiajunma/unipotentrepn/issues/527) | Both chain conditions proved | [Restriction to a sign kernel](../../CombUnipotent/Howe/RestrictionChains.lean) and the [orthogonal subgroup](../../CombUnipotent/Howe/RestrictionOrthogonal.lean) cover every closed invariant subspace, including the empty D case. The category comparison is in [#439](https://github.com/jiajunma/unipotentrepn/issues/439). |
| [#453](https://github.com/jiajunma/unipotentrepn/issues/453) | Projection from a filtration | [Filtered quotient](../../CombUnipotent/Theory/DistributionFiltered.lean) and the two principal applications use the series on the chosen quotient. For an oriented flag, #439 supplies the series from the chart and the reading. |
| [#468](https://github.com/jiajunma/unipotentrepn/issues/468) | Full-group transfer proved | [Standard families](../../CombUnipotent/Theory/StandardFamily.lean) use the actual series and trace comparison. The block lemma requires additivity and independence of characters. |
| [#499](https://github.com/jiajunma/unipotentrepn/issues/499) | Series on the original phased residual proved | [Ambient series](../../CombUnipotent/Howe/GeneratedAmbient.lean) uses the two proved chain conditions on that object. |
| [#500](https://github.com/jiajunma/unipotentrepn/issues/500) | Both chain conditions proved | [Scalar chains](../../CombUnipotent/Howe/ScalarEvenChains.lean) covers the natural and reciprocal characters on every plane of the scalar constructor. The character inputs and generation of the category are separate. |
| [#393](https://github.com/jiajunma/unipotentrepn/issues/393) | The length field and category list retired | [Tower series](../../CombUnipotent/Theory/TowerFromPairs.lean) and [real category](../../CombUnipotent/Theory/GoodCoinvariantScoped.lean) use the input chart on valid signatures. See #439 for the character spaces. The generated ambient category is tracked in #437. |
| [#572](https://github.com/jiajunma/unipotentrepn/issues/572) | Transport of the full center verified | [Duflo transport](../../CombUnipotent/Theory/DufloMatrix.lean) gives the same maximal two-sided ideal after pullback. #573 identifies the given real chart. |
| [#573](https://github.com/jiajunma/unipotentrepn/issues/573) | Verified on the actual defining space | Use [adapted coordinates](../../CombUnipotent/Theory/JAMSGroupLie.lean) and the existing complexified Lie chart to obtain the [matrix presentation](../../CombUnipotent/Theory/GoodOscillatorMatrixModel.lean). The [pullback formula](../../CombUnipotent/Theory/GoodOscillatorChartDuflo.lean) applies to every allowed Cartan list, including rank zero. DLM1. The downstream migration is #574. |
| [#560](https://github.com/jiajunma/unipotentrepn/issues/560) | Complete catalog and quotient tower verified | [Full tower](../../CombUnipotent/Howe/FullTower.lean) uses the original groups and oscillator actions. A match with an old label requires smooth membership on the given chart. |
| [#312](https://github.com/jiajunma/unipotentrepn/issues/312) | Statement and reduction checked | [JAMS Theorem 2.1](../../CombUnipotent/Theory/JAMSUnitarity.lean) has no registration parameter. JAM1–JAM3 cover its matrix and ideal definitions and both equivalences. The independent import audit (4892137) also checked that the [unfinished proof](../../Drafts/JAMS21.lean) has exactly this type. Only the draft uses `sorryAx`. The ideal comparison is proved in #313. The linear (#320), unitary (#321) and classical proofs (#322) remain open under #19. |
| [#333](https://github.com/jiajunma/unipotentrepn/issues/333) | Proved | [The action of the full group](../../CombUnipotent/Theory/JAMSFullGroupTests.lean) and [its invariant kernel](../../CombUnipotent/Theory/JAMSInvariantKernel.lean) include the determinant-negative orthogonal component and the determinant cover. The full center equals the fixed algebra in type A. In general only the inclusion of invariants in the center is asserted. |
| [#345](https://github.com/jiajunma/unipotentrepn/issues/345) | Proved | [The type A kernel](../../CombUnipotent/Theory/JAMSLinearCentralKernel.lean), [Weyl orbit](../../CombUnipotent/Theory/JAMSLinearWeyl.lean) and [four rows](../../CombUnipotent/Theory/JAMSLinearRows.lean) use the upper triangular Verma module and half-neutral list in each valid dimension. The converse with the maximal annihilator is tracked in #358. |
| [#360](https://github.com/jiajunma/unipotentrepn/issues/360) | Proved | [Uniqueness](../../CombUnipotent/Theory/JAMSDifferentialUnique.lean) and substitution on the [two linear](../../CombUnipotent/Theory/JAMSLinearDifferential.lean) and [two unitary](../../CombUnipotent/Theory/JAMSUnitaryDifferential.lean) actions include all ranks and signatures. The existence of a differential is a separate condition. |
| [#375](https://github.com/jiajunma/unipotentrepn/issues/375) | Proved | [The radical is the center](../../CombUnipotent/Theory/JAMSMatrixRadical.lean) and [the diagonal is Cartan](../../CombUnipotent/Theory/JAMSDiagonalCartan.lean) on the matrix algebras of #312. The upper triangular Borel and its projection are proved in #387. |
| [#358](https://github.com/jiajunma/unipotentrepn/issues/358) | Proved | [The two annihilator tests](../../CombUnipotent/Theory/JAMSTypeAAnnihilator.lean) hold on the same differential for all real, quaternionic, ordinary unitary and covered unitary rows. [The existential form](../../CombUnipotent/Theory/JAMSSpecialCriterion.lean) retains the category and differentiation conditions. |
| [#370](https://github.com/jiajunma/unipotentrepn/issues/370) | Proved for all sizes, including zero | [The single row test](../../CombUnipotent/Theory/JAMSSingleRow.lean) is equivalent to zero Lie action on a nonzero space. [The reduction of Theorem 2.1](../../CombUnipotent/Theory/JAMSMultirow.lean) removes all such cases in both linear and both unitary rows. |
| [#387](https://github.com/jiajunma/unipotentrepn/issues/387) | Proved | [Maximal solvability](../../CombUnipotent/Theory/JAMSUpperMaximal.lean) and [the Borel flag](../../CombUnipotent/Theory/JAMSMatrixFlag.lean) use the original columns, including the empty case. [The relation comparison](../../CombUnipotent/Theory/JAMSMatrixVerma.lean) keeps its shift hypothesis. Root normalization and the coordinate sum are tracked in #413 and #416. |
| [#381](https://github.com/jiajunma/unipotentrepn/issues/381) | Proved | [The greatest stable ideal](../../CombUnipotent/Theory/JAMSFixedGreatest.lean) exists over every restriction of a full central character. [The annihilator comparison](../../CombUnipotent/Theory/JAMSStableComparison.lean) uses the same nonzero space and includes the outer orthogonal action. The kernel identification is explicit. |
| [#416](https://github.com/jiajunma/unipotentrepn/issues/416) | Proved | [The reflected sum](../../CombUnipotent/Theory/JAMSReflectedSum.lean) gives the prescribed coefficients. [The scalar](../../CombUnipotent/Theory/JAMSWeightSplit.lean) splits at all classical sizes. The identification with actual positive roots is separate (#413, #434). |
| [#413](https://github.com/jiajunma/unipotentrepn/issues/413) | Proved | [The positive system](../../CombUnipotent/Theory/JAMSMatrixRoots.lean) is constructed on the given flag. [A trace calculation](../../CombUnipotent/Theory/JAMSRootNonvanishing.lean) proves nonvanishing for the normalization. The sum over canonical pairs is compared separately in #449. |
| [#434](https://github.com/jiajunma/unipotentrepn/issues/434) | Proved | [Upper triangular witnesses](../../CombUnipotent/Theory/JAMSSlotWitness.lean) and [separation](../../CombUnipotent/Theory/JAMSSlotSeparation.lean) hold on all the admissible sizes. Comparison with the positive system is part of #449. |
| [#440](https://github.com/jiajunma/unipotentrepn/issues/440) | Proved | [The six sizes](../../CombUnipotent/Theory/JAMSSignatureSizes.lean) justify the [parameter identity](../../CombUnipotent/Theory/JAMSSignatureShift.lean) in the original relations. The [coordinate tests](../../CombUnipotent/Theory/JAMSNeutralRecovery.lean) recover the doubled parameter list. |
| [#442](https://github.com/jiajunma/unipotentrepn/issues/442) | Proved | The [fixed basis test](../../CombUnipotent/Theory/JAMSAdaptedTest.lean) transports the differential and annihilation on the original representation by the [full isometry group](../../CombUnipotent/Theory/JAMSBasisTransition.lean). Existence of the basis and differential are separate. |
| [#454](https://github.com/jiajunma/unipotentrepn/issues/454) | Proved | The [weak scalar derivatives](../../CombUnipotent/Theory/JAMSPathExistence.lean) determine a continuous operator on the entire space. The [two applications](../../CombUnipotent/Theory/JAMSPathCategory.lean) use only the topological and smoothness fields. |
| [#456](https://github.com/jiajunma/unipotentrepn/issues/456) | Proved | The [identification of bilinear forms](../../CombUnipotent/Theory/JAMSBilinearIdentification.lean) constructs an [adapted basis](../../CombUnipotent/Theory/JAMSAdaptedExistence.lean) for the actual defining space of every signature. |
| [#467](https://github.com/jiajunma/unipotentrepn/issues/467) | Proved | The [extension](../../CombUnipotent/Theory/JAMSRealEnveloping.lean) works for arbitrary representation dimension from a real Lie action and bijective real and imaginary coordinates in the prescribed matrix algebra. |
| [#477](https://github.com/jiajunma/unipotentrepn/issues/477) | Proved | The [column isomorphism](../../CombUnipotent/Theory/JAMSColumnIdentities.lean) takes the polar group matrices to the exact original path model. The [infinitesimal equation](../../CombUnipotent/Theory/JAMSCoordinatesLie.lean) holds in both directions for every adapted basis. |
| [#486](https://github.com/jiajunma/unipotentrepn/issues/486) | Proved | [The group projection](../../CombUnipotent/Theory/JAMSUnitaryKernel.lean) is continuous with finite kernel. [The real submodule](../../CombUnipotent/Theory/JAMSUnitaryRealForm.lean) admits all exponential lifts and gives unique pair coordinates at every signature. |
| [#471](https://github.com/jiajunma/unipotentrepn/issues/471) | Proved | [The native tangent](../../CombUnipotent/Theory/JAMSNativeTangent.lean) and [its unique pair coordinates](../../CombUnipotent/Theory/JAMSNativeComplexification.lean) on the complex infinitesimal isometries use the original defining space and its real structure. |
| [#484](https://github.com/jiajunma/unipotentrepn/issues/484) | Proved | [The products](../../CombUnipotent/Theory/JAMSQuaternionProduct.lean) preserve the two general linear actions with the given block signs. [The real pair maps](../../CombUnipotent/Theory/JAMSColumnBijections.lean) are bijective in every dimension. |
| [#488](https://github.com/jiajunma/unipotentrepn/issues/488) | Proved | [The velocity criterion](../../CombUnipotent/Theory/JAMSUniqueRealDifferential.lean) yields the unique matrix differential from a real Lie action, bijective pair coordinates and both comparisons with actual paths. |
| [#482](https://github.com/jiajunma/unipotentrepn/issues/482) | Proved | [All matrix velocities](../../CombUnipotent/Theory/JAMSMatrixVelocities.lean) are recovered under the difference and exponential hypotheses. [Conjugation differentiates](../../CombUnipotent/Theory/JAMSMatrixAdjointDerivative.lean) in the original submodule to the commutator. |
| [#506](https://github.com/jiajunma/unipotentrepn/issues/506) | Proved | [Scalar derivatives](../../CombUnipotent/Theory/JAMSScalarVelocities.lean) on the original space factor through real-linear functionals on the ambient algebra. [The resulting real-linear operator](../../CombUnipotent/Theory/JAMSLinearVelocity.lean) is unique. |
| [#512](https://github.com/jiajunma/unipotentrepn/issues/512) | Proved | [Native columns](../../CombUnipotent/Theory/JAMSNativeColumnLaws.lean) preserve brackets and real scalars and give a unique real and imaginary decomposition. [The real Lie action](../../CombUnipotent/Theory/JAMSNativeRealAction.lean) realizes every derivative on the given space. |
| [#522](https://github.com/jiajunma/unipotentrepn/issues/522) | Proved | [The diagonal has all string eigenvalues](../../CombUnipotent/Theory/JAMSAxisSpectrum.lean) and [its half has the prescribed half-trace pairing](../../CombUnipotent/Theory/JAMSMetaplecticTrace.lean). Both facts use the original metaplectic dimension, including zero. |
| [#525](https://github.com/jiajunma/unipotentrepn/issues/525) | Proved | [The type A map](../../CombUnipotent/Theory/JAMSTypeAColumnLaws.lean) identifies the complexified real velocity algebra. The [unit group](../../CombUnipotent/Theory/JAMSUnitVelocities.lean) and [unitary reindexing](../../CombUnipotent/Theory/JAMSUnitaryReindex.lean) results apply to the prescribed matrices in all dimensions. |
| [#449](https://github.com/jiajunma/unipotentrepn/issues/449) | Proved | [The positive half sum](../../CombUnipotent/Theory/JAMSRootHalfSum.lean) identifies the [cyclic relations](../../CombUnipotent/Theory/JAMSClassicalVerma.lean). [The signature comparisons](../../CombUnipotent/Theory/JAMSSignatureCriterion.lean) identify the restricted character kernel and the largest stable part of the annihilator. |
| [#530](https://github.com/jiajunma/unipotentrepn/issues/530) | Proved | [The operator commutator](../../CombUnipotent/Theory/JAMSVelocityBracket.lean) is the derivative of conjugation on the given polynormable space. [The real Lie action](../../CombUnipotent/Theory/JAMSMatrixRealAction.lean) realizes all velocity and path tests. |
| [#535](https://github.com/jiajunma/unipotentrepn/issues/535) | Proved | [Each adapted basis](../../CombUnipotent/Theory/JAMSNativeUnique.lean) gives a unique action of the specified complex envelope. [Changing the basis](../../CombUnipotent/Theory/JAMSNativeDerivedLaws.lean) transports that action, and [its generators](../../CombUnipotent/Theory/JAMSNativeLength.lean) agree with the actual noncompact derivatives in the length test. |
| [#544](https://github.com/jiajunma/unipotentrepn/issues/544) | Proved | [The two lists](../../CombUnipotent/Theory/JAMSTripleStrings.lean) compute the half-neutral parameter with multiplicities. [Every given raising operator](../../CombUnipotent/Theory/JAMSTripleParameters.lean) of the stated ranks has a completion, and every completion gives those coordinates. |
| [#552](https://github.com/jiajunma/unipotentrepn/issues/552) | Proved | [The two projection kernels](../../CombUnipotent/Theory/JAMSProjectionSigns.lean) each have a unique element other than the identity on the covered rows. [The sign of that element](../../CombUnipotent/Theory/JAMSDeckSigns.lean) gives precisely the genuine condition on each original action. |
| [#561](https://github.com/jiajunma/unipotentrepn/issues/561) | Proved | [The path extension](../../CombUnipotent/Theory/JAMSTypeAExtension.lean) constructs the differential independently of growth, length and the partition. [The four concrete rows](../../CombUnipotent/Theory/JAMSTypeADerivedLaws.lean) give uniqueness and the category equivalence at the chosen derivative. |
| [#555](https://github.com/jiajunma/unipotentrepn/issues/555) | Proved | [The ideal](../../CombUnipotent/Theory/JAMSOrbitIdeal.lean) depends only on the invariant character. [It is greatest](../../CombUnipotent/Theory/JAMSOrbitGreatest.lean) over that character, and [its containment in the action kernel](../../CombUnipotent/Theory/JAMSOrbitTests.lean) is equivalent to the cyclic test in every admissible row. |
| [#584](https://github.com/jiajunma/unipotentrepn/issues/584) | Proved | [The lifted polar axis](../../CombUnipotent/Theory/JAMSNativePolarPath.lean) and [the operator image](../../CombUnipotent/Theory/JAMSNativeCompactImage.lean) give [unitarity](../../CombUnipotent/Theory/JAMSNativeZeroUnitary.lean) for a simple smooth moderate action with zero Lie action in one adapted basis. |
| [#585](https://github.com/jiajunma/unipotentrepn/issues/585) | Proved | [The principal strings](../../CombUnipotent/Theory/JAMSPrincipalList.lean) give [the shift](../../CombUnipotent/Theory/JAMSPrincipalShift.lean) and [zero weight](../../CombUnipotent/Theory/JAMSPrincipalWeight.lean) in B, D, D*, C and C*. [The first metaplectic entry](../../CombUnipotent/Theory/JAMSPrincipalEntries.lean) differs by one in positive size. |
| [#313](https://github.com/jiajunma/unipotentrepn/issues/313) | Proved on all ten groups | [Duflo for the three matrix families](../../CombUnipotent/Theory/JAMSDuflo.lean) holds at every full central character (#353). [The stable ideal and annihilator test](../../CombUnipotent/Theory/JAMSFullKernel.lean) follow when the two kernels coincide. The full group test and the type A central character are proved (#333, #345). The four type A rows now have the annihilator comparison on the original differential (#358). The greatest ideal over any restricted character is proved for the full group (#381). For the six other signatures, the invariant kernels and the stable annihilator comparisons on nonzero modules are proved (#449). The metaplectic half-trace normalization is checked in #522. The [full comparison](../../CombUnipotent/Theory/JAMSAnnihilator.lean) uses the unique derivatives from #535 and #561, both signs from #552 and the paper ideal from #555. [The equivalent statement of Theorem 2.1](../../CombUnipotent/Theory/JAMSTheoremIdeal.lean) retains unitarity as the goal. |
| [#587](https://github.com/jiajunma/unipotentrepn/issues/587) | Proved | [At zero highest weight](../../CombUnipotent/Theory/JAMSAugmentationGreatest.lean) the greatest proper stable ideal is the augmentation kernel. [Its action test](../../CombUnipotent/Theory/JAMSZeroWeightCriterion.lean) is vanishing of all generators in each of the six classical rows. |
| [#607](https://github.com/jiajunma/unipotentrepn/issues/607) | Proved | [The augmentation](../../CombUnipotent/Theory/JAMSTrivialPaths.lean) differentiates an action trivial on all one-parameter subgroups. [The unique derivative](../../CombUnipotent/Theory/JAMSTrivialDerived.lean) vanishes on Lie generators. [The scalar line](../../CombUnipotent/Theory/JAMSNativeScalar.lean) satisfies the path and category conditions. |
| [#632](https://github.com/jiajunma/unipotentrepn/issues/632) | Proved | [The skew projection](../../CombUnipotent/Theory/JAMSMatrixSkewEquivariance.lean) intertwines the whole isometry group and commutators with its Lie algebra. It is twice the identity on Lie elements. |
| [#645](https://github.com/jiajunma/unipotentrepn/issues/645) | Proved | [The ordered contraction](../../CombUnipotent/Theory/JAMSFormInvariant.lean) is fixed by the full complex isometry group in every orthogonal and even symplectic dimension. |
| [#646](https://github.com/jiajunma/unipotentrepn/issues/646) | Proved | [The opposite and diagonal brackets](../../CombUnipotent/Theory/JAMSOppositeGenerators.lean) give the actual reflected weights, antidiagonal multiplicities and positive coroot increment in the Lie and enveloping algebras. |
| [#631](https://github.com/jiajunma/unipotentrepn/issues/631) | Proved | [The sharp norm comparison](../../CombUnipotent/Theory/JAMSClassicalNormRigidity.lean) identifies every equality case for the six classical rows. In positive metaplectic dimension the inequality is strict. |
| [#655](https://github.com/jiajunma/unipotentrepn/issues/655) | Proved | [The compact operator criterion](../../CombUnipotent/Theory/JAMSClassicalFiniteDimension.lean) gives finite dimension at real rank zero and for simple smooth moderate actions with zero derivative in one adapted basis. |
| [#605](https://github.com/jiajunma/unipotentrepn/issues/605) | Proved | [The principal packet](../../CombUnipotent/Theory/JAMSPrincipalApplication.lean) is nonempty and unitary in B, D, D*, C and C*. A test on all one-parameter subgroups characterizes membership. The remaining positive real rank cases of #322 are explicit. |
| [#657](https://github.com/jiajunma/unipotentrepn/issues/657) | Proved | [The highest-weight calculation](../../CombUnipotent/Theory/JAMSReflectedNonnegative.lean) forces the real part of the quadratic scalar to be nonnegative on every nonzero finite Lie subspace, excluding the orthogonal plane. |
| [#656](https://github.com/jiajunma/unipotentrepn/issues/656) | Proved | [The full invariant kernel](../../CombUnipotent/Theory/JAMSFormAction.lean) gives the scalar of the ordered quadratic contraction for any admissible doubled list, including the six standard groups with their original derivatives. |
| [#661](https://github.com/jiajunma/unipotentrepn/issues/661) | Proved | [The signed coordinate loop](../../CombUnipotent/Theory/JAMSGenuineInfinite.lean) excludes finite-dimensional Lie subspaces and single-row parameters for every genuine special action of positive total size. |
| [#660](https://github.com/jiajunma/unipotentrepn/issues/660) | Proved | [The type A criterion](../../CombUnipotent/Theory/JAMSFiniteParameters.lean) identifies finite dimension with at most one row on both general linear groups and both signed unitary rows. Multiple rows require division-ring rank at least two or an indefinite signature. |
| [#662](https://github.com/jiajunma/unipotentrepn/issues/662) | Proved | [Algebraic subquotients](../../CombUnipotent/Theory/JAMSSectionSpecial.lean) inherit the same annihilator test from the ambient action. A nonzero finite-dimensional Lie subquotient exists at a type A parameter exactly for at most one row. |
| [#659](https://github.com/jiajunma/unipotentrepn/issues/659) | Proved | [The six classical criteria](../../CombUnipotent/Theory/JAMSPieceReduction.lean) identify finite-dimensional special actions with the principal partition outside positive metaplectic dimension. These cases are unitary, and every other parameter excludes finite Lie pieces. |
| [#321](https://github.com/jiajunma/unipotentrepn/issues/321) | Definite signatures, single rows, total sizes at most two, odd covered sizes and the minimal dual family settled | [Theorem 2.1 on the compact groups](../../CombUnipotent/Theory/JAMSCompact.lean) covers every partition for both phases when either index vanishes (#339). The reduction in #370 leaves the signatures with both indices positive and at least two rows. In odd size there is no genuine special action on the cover (#483). The type A ideal comparison is proved in #358. With #493 and [the two phases at the minimal parameter](../../CombUnipotent/Theory/JAMSMinimalUnitarity.lean) in #630, the exact remainder has both indices positive, total size at least three, even size for the cover, and at least two parts. The partition [N−1,1] is excluded. |
| [#483](https://github.com/jiajunma/unipotentrepn/issues/483) | The lifted scalar circle in every signature | [Normalization and the odd obstruction](../../CombUnipotent/Theory/JAMSOddGenuine.lean) give determinant one and phase one representatives for the operators in positive size. Odd size excludes all genuine special actions on the cover. |
| [#490](https://github.com/jiajunma/unipotentrepn/issues/490) | Proved in both directions | [The Cayley comparison](../../CombUnipotent/Theory/JAMSCayleyImage.lean) identifies the full determinant one image and checks the height in the signature coordinates. The lift to the two groups is in #492. |
| [#492](https://github.com/jiajunma/unipotentrepn/issues/492) | Proved on the original action | [The phase-one lift](../../CombUnipotent/Theory/JAMSCayleyPaths.lean) gives the four paths and recovers all operators in signature (1,1) with one representative. The differential equations remain in #493. |
| [#493](https://github.com/jiajunma/unipotentrepn/issues/493) | Proved for both groups in signature (1,1) | [The original action](../../CombUnipotent/Theory/JAMSUnitaryOneOne.lean) is unitarizable for both partitions. The remaining indefinite range has size at least three, even for genuine actions. |
| [#316](https://github.com/jiajunma/unipotentrepn/issues/316) | Projection criteria proved | The [native head](../../CombUnipotent/Howe/ProjectionHead.lean), [kernel and transport](../../CombUnipotent/Howe/ProjectionIntegral.lean) and [twists](../../CombUnipotent/Howe/ProjectionPainted.lean) apply to the actual projection. [Stabilizer upper bounds](../../CombUnipotent/Howe/ProjectionEstimate.lean) hold throughout the full and integral towers, including zero outputs. [Initial cycles](../../CombUnipotent/Howe/ProjectionTiny.lean) and [differentiation](../../CombUnipotent/Howe/ProjectionDerivatives.lean) are proved. The [terminal support criterion](../../CombUnipotent/Howe/ProjectionTerminal.lean) reduces the lower estimate to meeting the predicted points on the last integral action alone. The [central test](../../CombUnipotent/Howe/ProjectionCentral.lean) retains the infinitesimal character and primitive ideal inputs. See #16, #17, #173 and #19. [Singleton detection](../../CombUnipotent/Howe/CenterSingleton.lean) suffices at the [occupied two-row cases](../../CombUnipotent/Howe/CenterTwo.lean) without a separate lower cycle hypothesis. See [#386](https://github.com/jiajunma/unipotentrepn/issues/386) for the growth approach to detection. The [two-row head](../../CombUnipotent/Howe/ProjectionOccupied.lean) holds with arbitrary step data in those signatures. The [coefficient and point criteria](../../CombUnipotent/Howe/ProjectionConclusion.lean) identify the prescribed map and metric under the indicated hypotheses. The general case of Theorem 10.9 remains open in #19. See [translation credits](howe_authors.tsv). |
| [#372](https://github.com/jiajunma/unipotentrepn/issues/372) | Proved for zero Lie action | [The normalization path](../../CombUnipotent/Theory/JAMSLiftPath.lean) has determinant and phase one. [The invariant form on the original space](../../CombUnipotent/Theory/JAMSZeroUnitary.lean) applies in all signatures when the differential vanishes, with no quotient by the covering kernel. The orbit condition is treated in #370. |
| [#425](https://github.com/jiajunma/unipotentrepn/issues/425) | Proved on nonzero complex Fréchet actions | [Matched rotation modes](../../CombUnipotent/Theory/JAMSMatchedMode.lean) have nonzero pairing and the same signed integral frequency, including zero. The average takes values in the given space. |
| [#427](https://github.com/jiajunma/unipotentrepn/issues/427) | Proved under the two weak flows, root identities and exponential growth | [The boundary form](../../CombUnipotent/Theory/JAMSBoundaryForm.lean) on the original space is continuous and nonzero, kills the lower generator and transforms by the diagonal character. The actual group hypotheses remain in #428. |
| [#428](https://github.com/jiajunma/unipotentrepn/issues/428) | Proved for every real special action in size two | [The two real partitions](../../CombUnipotent/Theory/JAMSRealTwo.lean) cover both determinant signs, including the singular case without a dimension hypothesis. The real restriction in Theorem 2.1 now starts at rank three. |
| [#517](https://github.com/jiajunma/unipotentrepn/issues/517) | Proved for every nonzero action with continuous orbit maps and separating dual | [The compact maximum principle](../../CombUnipotent/Theory/JAMSCompactSquares.lean) gives the scalar sign for weak generators preserving a common compact set containing the identity. The quaternionic application is proved in #520. |
| [#556](https://github.com/jiajunma/unipotentrepn/issues/556) | Proved for compact images | [The common finite piece](../../CombUnipotent/Theory/JAMSFiniteCompactPiece.lean) is stable under the compact action and every weak generator with flow in that image. The ordinary unitary application is in #559. |
| [#591](https://github.com/jiajunma/unipotentrepn/issues/591) | Proved for compact images | [Averaging a dual weight](../../CombUnipotent/Theory/JAMSCompactWeight.lean) gives a nonzero continuous positive semidefinite form and the compact skew equations. Issue #598 applies it to the block weights. |
| [#622](https://github.com/jiajunma/unipotentrepn/issues/622) | Proved for weak flows and weights with the stated translation bound | [The product rule](../../CombUnipotent/Theory/JAMSWeakFormDerivative.lean) and [the weighted Haar estimate](../../CombUnipotent/Theory/JAMSWeightedDerivative.lean) use only continuous orbits and compactly supported tests. The polynomial estimate for the successive forms is proved in #624. |
| [#623](https://github.com/jiajunma/unipotentrepn/issues/623) | Proved | [A common decay weight](../../CombUnipotent/Theory/JAMSDecayWeight.lean) works on both signed groups with arbitrary block sizes, using the two-sided projection, the actual phase, and the reindexed height. The weighted integral of the successive forms is bounded in #624. |
| [#624](https://github.com/jiajunma/unipotentrepn/issues/624) | Proved | [The weighted mass bound](../../CombUnipotent/Theory/JAMSBlockIntegral.lean) uses the measured directions and level properties on the original space. The same exponent works at every level for all vectors with finite initial mass. |
| [#557](https://github.com/jiajunma/unipotentrepn/issues/557) | Proved with both returns explicit | [The shifted product obstruction](../../CombUnipotent/Theory/JAMSOrdinaryPair.lean) rules out a nonzero finite subspace stable under A, E and F. The ordinary group application is in #559. |
| [#590](https://github.com/jiajunma/unipotentrepn/issues/590) | Proved under the shifted minors | [The block polynomials](../../CombUnipotent/Theory/JAMSBlockCasimir.lean) give the compact Casimir and ordered opposite product for arbitrary block sizes. The application to dual weights is in #595. |
| [#595](https://github.com/jiajunma/unipotentrepn/issues/595) | Proved with explicit matrix and form hypotheses | [Dual weight descent](../../CombUnipotent/Theory/JAMSExtremalWeight.lean) reaches an endpoint and gives vanishing in the appropriate off-block direction. The application to genuine actions is in #598. |
| [#598](https://github.com/jiajunma/unipotentrepn/issues/598) | Proved | [The extremal form](../../CombUnipotent/Theory/JAMSGenuineExtremalForm.lean) comes from the actual differential, with the compact adjoints, matrix continuity, both endpoint alternatives and the corresponding vanishing. Issue #626 treats invariance under the full group. |
| [#621](https://github.com/jiajunma/unipotentrepn/issues/621) | Proved | [The normalized forms](../../CombUnipotent/Theory/JAMSSuccessiveForms.lean) satisfy the two compact adjoints and the cross relation at every positive level. The proof takes the starting form explicitly. Issue #626 sums the compact integrals and proves full invariance. |
| [#625](https://github.com/jiajunma/unipotentrepn/issues/625) | Proved | [Entry covariance and compact decay](../../CombUnipotent/Theory/JAMSCompactWeightDecay.lean) hold for either phase and block order, with the indicated hypotheses on the action, the differential, the forms and the initial polynomial bound. The sum and its full invariance are treated in #626. |
| [#626](https://github.com/jiajunma/unipotentrepn/issues/626) | Proved | [Unitarity from compact decay](../../CombUnipotent/Theory/JAMSCompactUnitarity.lean) holds on the given simple action of either signed group, with the differentiating action, initial positivity, level properties, cross adjoints and compact rapid bounds. Both orders are proved. Issue #630 supplies the inputs for the minimal packet. |
| [#630](https://github.com/jiajunma/unipotentrepn/issues/630) | Proved | [The minimal family on both unitary rows](../../CombUnipotent/Theory/JAMSMinimalUnitarity.lean) is unitary on every given special action at [N−1,1] for N ≥ 2. No extra input is required. The remaining assertion for #321 excludes this partition and retains all the earlier signature and parity restrictions. |
| [#676](https://github.com/jiajunma/unipotentrepn/issues/676) | Proved | [The signed chain calculation](../../CombUnipotent/Analytic/UnitarySignedConditions.lean) computes the two signed sums, characterizes their corrected integrality by paired bad heights and gives the precise signature criterion before and after the split. The matrix comparison is #684. Character integration and detection remain in #562. |
| [#558](https://github.com/jiajunma/unipotentrepn/issues/558) | Proved on the original ordinary group | [Two same-sign coordinates](../../CombUnipotent/Theory/JAMSOrdinaryCompactPair.lean) give four weak compact directions for every signature of total size at least three, including definite signatures. Both coordinate circles return at two pi. |
| [#592](https://github.com/jiajunma/unipotentrepn/issues/592) | Proved in every signature | [The first block circle](../../CombUnipotent/Theory/JAMSUnitaryBlockMode.lean) gives a nonzero continuous dual weight for the first block trace, including on the determinant cover. The extremal form is constructed in #598. |
| [#322](https://github.com/jiajunma/unipotentrepn/issues/322) | Real rank zero proved | [Theorem 2.1 on compact classical groups](../../CombUnipotent/Theory/JAMSClassicalCompact.lean) includes every valid signature of real rank zero, all admitted partitions, the low-dimensional D* case and the metaplectic test (#354). The remaining classical statement concerns exactly the signatures of positive real rank. |
| [#320](https://github.com/jiajunma/unipotentrepn/issues/320) | Real ranks zero through two, quaternionic ranks zero and one, and all single rows proved | [The linear rows](../../CombUnipotent/Theory/JAMSLinear.lean) have trivial positive scalar action in every rank. The [remaining cases](../../CombUnipotent/Theory/JAMSRealTwo.lean) have at least two rows in the dual partition and rank at least three over the reals or at least two over the quaternions (#340, #370, #428). |
| [#361](https://github.com/jiajunma/unipotentrepn/issues/361) | Proved | For the M row [squared momentum](../../CombUnipotent/Howe/ProjectionParity.lean) and [graded support](../../CombUnipotent/Howe/ProjectionEscape.lean) give a nonzero signed open coefficient. The singleton bound gives the exact marking. [Theorem 10.9 at height one](../../CombUnipotent/Howe/ProjectionFirstCycle.lean) holds for all six kinds and the cycle is the same on every integral history. Higher rows and the infinitesimal character are separate. |
| [#371](https://github.com/jiajunma/unipotentrepn/issues/371) | Proved for zero Lie action | [Both linear rows](../../CombUnipotent/Theory/JAMSZeroLinear.lean) admit a form on the original space in every rank when the differential is zero. The single-row orbit comparison is separate (#370). |
| [#426](https://github.com/jiajunma/unipotentrepn/issues/426) | Proved from explicit action identities | [The lower triangular coefficient](../../CombUnipotent/Theory/JAMSBoundaryHilbert.lean) gives a nonzero invariant Hilbert map after finite translation. The shear flux vanishes over a period. The matrix identities and generation on real GL₂ belong to #428. |
| [#396](https://github.com/jiajunma/unipotentrepn/issues/396) | Proved in all sizes | [The quadratic central equation](../../CombUnipotent/Theory/JAMSQuadraticScalar.lean) holds for every action in the linear annihilator test at every integral list of the correct length. This computes the scalar used in #398. |
| [#397](https://github.com/jiajunma/unipotentrepn/issues/397) | Proved for every type A partition | [The squared length of the sorted neutral parameter](../../CombUnipotent/Theory/JAMSNeutralSquare.lean) equals the squared length of twice rho precisely for the empty list and the single rows. It is strictly smaller for every multirow partition. |
| [#518](https://github.com/jiajunma/unipotentrepn/issues/518) | Conditional identity and proved sign | [The compact sum](../../CombUnipotent/Theory/JAMSCompactScalar.lean) acts by the specified scalar under explicit minor equations. Its real part is positive for [2m−1,1]. The minors and paths are supplied by #516 and #519. |
| [#515](https://github.com/jiajunma/unipotentrepn/issues/515) | Proved for the auxiliary module | [The cyclic ideal](../../CombUnipotent/Theory/JAMSMonomialIdeal.lean) is proper and contains every shifted minor. The parameter is ordered with the singleton first. Transfer to special actions is in #516. |
| [#516](https://github.com/jiajunma/unipotentrepn/issues/516) | Proved | [The shifted minor identity](../../CombUnipotent/Theory/JAMSMinorTransfer.lean) holds for every action satisfying the type A annihilator test at [N−1,1] in size N ≥ 2. It holds on the entire space, including for N = 2 and odd N. |
| [#519](https://github.com/jiajunma/unipotentrepn/issues/519) | Proved for every quaternionic size | [The two skew families](../../CombUnipotent/Theory/JAMSQuaternionCompact.lean) are velocities of paths preserving a common compact set by right translation. Together with #516, these give the inputs needed for #520. |
| [#520](https://github.com/jiajunma/unipotentrepn/issues/520) | Proved | [The compact maximum argument](../../CombUnipotent/Theory/JAMSQuaternionMinimal.lean) excludes every positive quaternionic rank at [2m−1,1]. The updated linear equivalence leaves the real range and all other quaternionic parameters unchanged. |
| [#559](https://github.com/jiajunma/unipotentrepn/issues/559) | Proved | [The same-sign obstruction](../../CombUnipotent/Theory/JAMSOrdinaryMinimal.lean) excludes the ordinary parameter [N−1,1] in total size N ≥ 3 on a single nonzero finite compact piece. The equivalence there preserves the even genuine cases. Issue #630 gives their proof at this parameter. |
| [#398](https://github.com/jiajunma/unipotentrepn/issues/398) | Proved on all four type A rows | [The finite-dimensional criterion](../../CombUnipotent/Theory/JAMSFiniteCriterion.lean) characterizes the existence of a nonzero finite-dimensional Lie subspace. Every multirow special action is infinite-dimensional. Both unitary phases retain the required genuineness. |
| [#424](https://github.com/jiajunma/unipotentrepn/issues/424) | Proved for the stated scalar equations | [Affine asymptotics](../../CombUnipotent/Theory/JAMSRadialEstimate.lean) hold with a common growth exponent. [Nonvanishing](../../CombUnipotent/Theory/JAMSRadialMode.lean) uses the singular equation only for positive times. The representation supplies the equations in #427 and #428. |
| [#20](https://github.com/jiajunma/unipotentrepn/issues/20) | Partial | Counting 2.5 is proved for [the stated group and Lie algebra data](../src/chapters/analytic_evenness.tex). The [full matrix and product criteria](../src/chapters/analytic_products.tex) include discrete central quotients. Uniform realization for connected complex reductive groups and the other background statements remain open. |
| [#309](https://github.com/jiajunma/unipotentrepn/issues/309) | Proved | [Determinant exponential](../../CombUnipotent/Analytic/DeterminantCharacter.lean) and [both line tests](../../CombUnipotent/Analytic/DeterminantLines.lean) for every finite complex matrix, including size zero. |
| [#310](https://github.com/jiajunma/unipotentrepn/issues/310) | Partial | The [scalar splitting of centralizers](../../CombUnipotent/Analytic/SpecialFixSpace.lean), triples, weight comparison and nilpotent completion are proved. The intrinsic minimum criterion is still needed. |
| [#311](https://github.com/jiajunma/unipotentrepn/issues/311) | Partial | [Conjugation and normalization](../../CombUnipotent/Analytic/SpecialAdjointImage.lean), row coordinates, connectivity and the restricted adjoint exponential are proved. The local chart and the orbit test in the bundled model remain open. |
| [#97](https://github.com/jiajunma/unipotentrepn/issues/97) | Proved at the specified scope | [Independence](../../CombUnipotent/Analytic/Independent.lean), ordinary evenness and the [faithful converse](../../CombUnipotent/Analytic/Consequences.lean) for represented orbits, including the zero triple. |
| [#107](https://github.com/jiajunma/unipotentrepn/issues/107) | Proved at the specified scope | [Principal centrality](../../CombUnipotent/Analytic/Criterion.lean) from generating root spaces. [Invariance](../../CombUnipotent/Analytic/OrbitCriteria.lean) assumes a compatible pair preserving the principal orbit. |
| [#167](https://github.com/jiajunma/unipotentrepn/issues/167) | Proved at the specified scope | [Compatible maps](../src/chapters/analytic_comparison.tex) and represented orbits. Automorphism invariance uses a principal witness and a unique orbit of minimal centralizer. |
| [#168](https://github.com/jiajunma/unipotentrepn/issues/168) | Proved at the specified scope | [Discrete central quotients](../src/chapters/analytic_quotients.tex), including the center and lifting test in a tower. Quotients by tori require a separate Lie algebra comparison. |
| [#172](https://github.com/jiajunma/unipotentrepn/issues/172) | Proved at the specified scope | [The unit model](../src/chapters/analytic_unit_maps.tex) includes the adjoint exponential identity, algebra maps, integrality and neutral equations. Other reductive subgroups still need the corresponding Lie and exponential data. |
| [#182](https://github.com/jiajunma/unipotentrepn/issues/182) | Proved at the specified scope | [Differentiable homomorphisms](../src/chapters/analytic_unit_maps.tex) on unit groups. Automorphism invariance in general algebras uses a principal witness and uniqueness of its orbit. |
| [#193](https://github.com/jiajunma/unipotentrepn/issues/193) | Proved at the specified scope | [Matrix tests](../src/chapters/analytic_matrices.tex) on the full algebra for all sizes with the specified grading. No classification of principal triples is used. |
| [#201](https://github.com/jiajunma/unipotentrepn/issues/201) | Proved at the specified scope | [The matrix corner and the two signs](../src/chapters/analytic_corners.tex). Neutral exponentials square to one in the unit model. Quotients of GL by discrete central subgroups containing −1 detect even orbits for the standard grading. |
| [#225](https://github.com/jiajunma/unipotentrepn/issues/225) | Proved at the specified scope | [Intrinsic string coordinates](../src/chapters/analytic_strings.tex) give simultaneous raising and neutral coordinates and a triple for every nilpotent complex endomorphism. |
| [#226](https://github.com/jiajunma/unipotentrepn/issues/226) | Proved at the specified scope | [Head interpolation and the column pairing](../src/chapters/analytic_strings.tex) compute the full intertwiner dimension. The square sum characterizes minimality, including dimension zero. |
| [#227](https://github.com/jiajunma/unipotentrepn/issues/227) | Proved at the specified scope | [Principal exponentials](../src/chapters/analytic_products.tex) identify every minimal reference in the full matrix group, including in dimensions zero and one. |
| [#250](https://github.com/jiajunma/unipotentrepn/issues/250) | Proved at the specified scope | [Power rank inequalities](../src/chapters/analytic_strings.tex) imply monotonicity for every nilpotent source. The dimension increases by at least two on the boundary. Only the necessary direction of the closure order is used. |
| [#253](https://github.com/jiajunma/unipotentrepn/issues/253) | Proved at the specified scope | [Row parity and relative signs](../src/chapters/analytic_products.tex) give both orbit tests for all nilpotent matrices and the two cases of a discrete central quotient. |
| [#260](https://github.com/jiajunma/unipotentrepn/issues/260) | Proved at the specified scope | [Product centralizers and generation](../src/chapters/analytic_products.tex) give the minimum, principal witness and unique principal orbit for every finite tuple. |
| [#261](https://github.com/jiajunma/unipotentrepn/issues/261) | Proved at the specified scope | [The product sign tests](../src/chapters/analytic_products.tex) apply to every discrete central normal subgroup, including the trivial, simultaneous and independent sign subgroups. |
| [#1](https://github.com/jiajunma/unipotentrepn/issues/1) | Closed | JAMS 6.10 on the scalar representation, including the quotient and rank zero. [Proof](../../CombUnipotent/Analysis/ConvergentUnit.lean). |
| [#4](https://github.com/jiajunma/unipotentrepn/issues/4) | Closed | Counting 10.8, including the vacant metaplectic pair and the two quaternionic cell identities. [First two types](../../CombUnipotent/CountingProof/CMImageTotal.lean) and [quaternionic type](../../CombUnipotent/CountingProof/QuaternionicPaperImage.lean). |
| [#5](https://github.com/jiajunma/unipotentrepn/issues/5) | Closed | Both induction formulas of Counting 8.4 on the specified modules, including the Cartan test and good rank zero. [Proof](../../CombUnipotent/CountingProof/WeylLemma84.lean). |
| [#14](https://github.com/jiajunma/unipotentrepn/issues/14) | Type D comparison proved | For Counting 8.2, the [extra term](../../CombUnipotent/Specht/CartanDiscrepancyD.lean) from replacing the full signed group on the c-block by its even subgroup is determined for every finite-dimensional complex representation of the even group. The [module maps](../../CombUnipotent/Specht/CartanModuleD.lean) and their inverses realize the decomposition before and after restriction. The identification of the real coherent module and the wall calculation in Lean remain open. |
| [#21](https://github.com/jiajunma/unipotentrepn/issues/21) | Closed | All 13 printed examples have proofs for their combinatorial claims. The separate representation count in C-2.28 follows from explicit inputs tracked by [#14](https://github.com/jiajunma/unipotentrepn/issues/14). |
| [#2](https://github.com/jiajunma/unipotentrepn/issues/2) | Closed | All twelve corrected statements are proved. See the [first lift](../../CombUnipotent/Analysis/NativeFirstLift.lean), [unitarity for the prescribed dual](../../CombUnipotent/Analysis/NativePrescribedDual.lean), [smooth star quotient](../../CombUnipotent/Analysis/NativeStarSmooth.lean) and [both smooth duals in (7.7)](../../CombUnipotent/Analysis/NativeSmoothDouble.lean). The chapter and additional references cover 485 declarations in 129 modules. No registered input remains in this scope. The [tests](../../test.lean) exercise both strict thresholds and the two quaternionic rows at k = 2. |
| [#76](https://github.com/jiajunma/unipotentrepn/issues/76) | Closed | [Theorem 6.15](../../CombUnipotent/Analysis/NativePrescribedDual.lean) for every Haar normalization and the given smooth dual. Both signs of the witness, the limiting dimension and rank zero are included. Rapid generation and full-lift closure are unnecessary. See I2M and I2N. |
| [#26](https://github.com/jiajunma/unipotentrepn/issues/26) | Closed | [Full theta lifting](../../CombUnipotent/Analysis/NativeClosure.lean) preserves the Casselman–Wallach category for all normalized pairs, arbitrary finite-length sources, both covering characters, zero output and all tensor and quotient presentations. [Corrected JAMS 6.12](../../CombUnipotent/Analysis/NativeLift.lean) applies it to the source and the conjugate dual, without a closure input. The graph and simple head remain separate in [#27](https://github.com/jiajunma/unipotentrepn/issues/27). |
| [#60](https://github.com/jiajunma/unipotentrepn/issues/60) | Closed | [Finite length](../../CombUnipotent/Analysis/ThetaLength.lean) for every smooth moderate representation of a classical cover with compact admissibility, stability and the ascending condition. The [trace tensor](../../CombUnipotent/Analysis/ThetaTraceTensor.lean) and [lifted compact chart](../../CombUnipotent/Analysis/ThetaCompactChart.lean) verify the [criterion](../../CombUnipotent/Analysis/ThetaCriterion.lean) on the actual covers. Batches THC–THF include the application in #26. |
| [#93](https://github.com/jiajunma/unipotentrepn/issues/93) | Closed | [The vacuum criterion](../../CombUnipotent/Analysis/ThetaScalarLift.lean) and [its application](../../CombUnipotent/Analysis/NativeRallisAll.lean) prove nonvanishing, irreducibility and unitarity in JAMS 7.9(e) without registered inputs. This includes k and k−2, with dimension zero, on the same exterior blocks. The positive quotient theorem requires a surviving vacuum. General bilinear duality is tracked in #27. |
| [#105](https://github.com/jiajunma/unipotentrepn/issues/105) | Closed | [The compact character spaces](../../CombUnipotent/Howe/VacuumOpenEquiv.lean) correspond on every nonzero open quotient of a simple input. For sources with the inverse vacuum type, [the graph](../../CombUnipotent/Howe/VacuumGraph.lean), [simple head](../../CombUnipotent/Howe/VacuumOpen.lean) and [integral test](../../CombUnipotent/Howe/VacuumPrescribed.lean) are proved. General closed projections remain in [#65](https://github.com/jiajunma/unipotentrepn/issues/65). |
| [#115](https://github.com/jiajunma/unipotentrepn/issues/115) | Closed | [The canonical comparison](../../CombUnipotent/Analysis/ThetaCompare.lean) identifies the projections on every tensor class, including zero and reducible inputs. [The simple head](../../CombUnipotent/Analysis/ThetaIntegralHead.lean) and [the quotient metric](../../CombUnipotent/Analysis/ThetaHaarMetric.lean) are treated under their additional hypotheses. This comparison presupposes both integrals. |
| [#118](https://github.com/jiajunma/unipotentrepn/issues/118) | Closed | [Central traces](../../CombUnipotent/Howe/TraceCentral.lean), [real orbit contraction](../../CombUnipotent/Howe/TraceCoadjoint.lean) and [the product chart equations](../../CombUnipotent/Howe/TraceFrequency.lean) hold in all ranks. The application to limiting seminorms belongs to [#119](https://github.com/jiajunma/unipotentrepn/issues/119). |
| [#119](https://github.com/jiajunma/unipotentrepn/issues/119) | Closed | [Equivalent nonzero seminorms](../../CombUnipotent/Howe/LimitSeminorm.lean), [trace localization and contraction](../../CombUnipotent/Howe/TraceRescaled.lean) and [uniform exclusion](../../CombUnipotent/Howe/FrequencyExclude.lean) give [polynomial comparison](../../CombUnipotent/Howe/PolynomialBound.lean) on all native covers. |
| [#145](https://github.com/jiajunma/unipotentrepn/issues/145) | Closed | [Small faithful labels](../../CombUnipotent/Howe/SmoothLabels.lean), [the completed tensor projection](../../CombUnipotent/Howe/SmoothComparison.lean), [occurrence](../../CombUnipotent/Howe/SmoothOccurrence.lean) and [finite length](../../CombUnipotent/Howe/SmoothFinite.lean) for all six series. A simple source occurs with a unique simple target exactly when the full lift is nonzero. The [graph](../../CombUnipotent/Howe/SmoothDuality.lean) is a bijection on the occurring labels. The [seven smooth inputs](../../CombUnipotent/Howe/SmoothScope.lean), [unique maximal kernel and simple positive quotients](../../CombUnipotent/Howe/SmoothMaximal.lean) are proved on the tower. |
| [#154](https://github.com/jiajunma/unipotentrepn/issues/154) | Closed | [Initial lines](../../CombUnipotent/Howe/SmoothLine.lean), [recursive lifts](../../CombUnipotent/Howe/SmoothRows.lean) and [the twisted projection](../../CombUnipotent/Howe/SmoothProjection.lean) of (3.16) for all extended paintings. The [positive quotient implication](../../CombUnipotent/Howe/SmoothRowHead.lean) assumes a simple preceding row. Further claims of Theorem 10.9 include nonvanishing, positivity and the associated cycle equality. |
| [#170](https://github.com/jiajunma/unipotentrepn/issues/170) | Closed | [Haar averaging](../../CombUnipotent/Howe/CompactSourceSplit.lean) splits the full quotient for every compact source and any smooth Casselman–Wallach input. [Kernel equality](../../CombUnipotent/Howe/CompactSourceKernel.lean) identifies the two lift projections. The full lift is unitarizable, and is simple for simple input if nonzero. The [compact integral](../../CombUnipotent/Howe/CompactIntegral.lean) gives the full growth exponent. |
| [#179](https://github.com/jiajunma/unipotentrepn/issues/179) | Closed | [Any compact predecessor](../../CombUnipotent/Howe/CompactRow.lean) gives unitarity and the sharp coefficient bound. The [nonzero tensor theorem](../../CombUnipotent/Howe/OneOutput.lean) and [both oscillator characters](../../CombUnipotent/Howe/OneBoth.lean) prove the [initial and first smooth assertions](../../CombUnipotent/Howe/OneRow.lean) in all six families. The [section](../../CombUnipotent/Howe/OneSpace.lean) identifies the image with the prescribed character space. The orbit bound, associated cycles and longer recursion are outside this issue. |
| [#184](https://github.com/jiajunma/unipotentrepn/issues/184) | Closed | The induced maps are complex linear in the intertwiner and obey identity and composition. [Right exactness](../../CombUnipotent/Howe/FullExact.lean) includes the actual closed image at the middle and an open surjection. [Compact sources](../../CombUnipotent/Howe/FullCompact.lean) also preserve injections. Both results apply to the [twisted rows](../../CombUnipotent/Howe/FullRows.lean). |
| [#185](https://github.com/jiajunma/unipotentrepn/issues/185) | Closed | The [integral step](../../CombUnipotent/Howe/StepPrior.lean) and [two rows](../../CombUnipotent/Howe/StepTwo.lean) extend to [every height](../../CombUnipotent/Howe/IterateProperties.lean). The [comparison](../../CombUnipotent/Howe/IterateTransport.lean) implies [independence](../../CombUnipotent/Howe/IterateUnique.lean). [Separate tests](../../CombUnipotent/Howe/IterateAll.lean) govern equality with nonzero simple full rows. The general proof of those tests is outside this issue. |
| [#197](https://github.com/jiajunma/unipotentrepn/issues/197) | Closed | [Smooth transpose](../../CombUnipotent/Howe/DualExact.lean) and [prescribed forms](../../CombUnipotent/Howe/DualMetric.lean). The [induced maps](../../CombUnipotent/Howe/IntegralInduced.lean) preserve injections, open surjections and [short exact sequences with a unitarizable middle](../../CombUnipotent/Howe/IntegralExact.lean). See the [Haar factor for adjoints](../../CombUnipotent/Howe/IntegralAdjointLift.lean) and [twisted row formulas](../../CombUnipotent/Howe/IntegralRowMetric.lean). General exactness on nonsplit sequences is outside this result. |
| [#198](https://github.com/jiajunma/unipotentrepn/issues/198) | Closed | The [compact topology](../../CombUnipotent/Howe/SobolevTopology.lean), [specified smooth pair](../../CombUnipotent/Howe/SobolevPair.lean), [rows](../../CombUnipotent/Howe/SobolevRows.lean) and [normalized induction](../../CombUnipotent/Howe/SobolevInduction.lean) for unitarizable sources. See [all four doubling comparisons](../../CombUnipotent/Howe/SobolevResidual.lean) and [the real induction and cycle conditions in Lemma 10.6](../../CombUnipotent/Howe/SobolevDoubling.lean). |
| [#215](https://github.com/jiajunma/unipotentrepn/issues/215) | Closed | [Weak jets](../../CombUnipotent/Howe/CompactJetRange.lean) and [strong jets](../../CombUnipotent/Howe/CompactJetStrong.lean) identify the image in the given completion, also for [all real directions](../../CombUnipotent/Howe/CompactJetDirections.lean). The [stage](../../CombUnipotent/Howe/CompactJetStage.lean) assumes Casselman–Wallach, as do [the completed rows](../../CombUnipotent/Howe/CompactJetRows.lean). The registration under GoodGrowth.Regular alone is separate. |
| [#219](https://github.com/jiajunma/unipotentrepn/issues/219) | Closed | The [first derivative bound](../../CombUnipotent/Howe/ModerateFamily.lean) needs only a monic identity for the trace Casimir. The [compact topology](../../CombUnipotent/Howe/ModerateTopology.lean) and [paired version](../../CombUnipotent/Howe/ModeratePair.lean) work for all Casselman–Wallach sources in every common realization with the exact translation estimate. Genuineness enters the doubled source structure. |
| [#224](https://github.com/jiajunma/unipotentrepn/issues/224) | Closed | [Powers and transfer](../../CombUnipotent/Howe/PrescribedEstimate.lean) give the [unique smooth dual](../../CombUnipotent/Howe/PrescribedDual.lean) for every exact-cost completion, without a separate pairing estimate. This realizes [doubling](../../CombUnipotent/Howe/PrescribedDoubling.lean) and the [integral steps](../../CombUnipotent/Howe/PrescribedRows.lean) in that completion. |
| [#243](https://github.com/jiajunma/unipotentrepn/issues/243) | Closed | A [single column](../../CombUnipotent/Howe/CompactSurjection.lean) splits on [both quotients](../../CombUnipotent/Howe/CompactIntegralColumn.lean) for genuine compact sources under the opposite grading inequalities. The size criterion is [exact for surjectivity](../../CombUnipotent/Howe/CompactPolarization.lean). It gives the analytic conclusions on [two rows](../../CombUnipotent/Howe/CompactTwo.lean) except for the metaplectic tie. |
| [#255](https://github.com/jiajunma/unipotentrepn/issues/255) | Closed | The [actual first row](../../CombUnipotent/Howe/CompactFirst.lean) supplies a common fixed vector at the metaplectic tie. Its [vacuum class](../../CombUnipotent/Howe/CompactMetaplectic.lean) proves the [compact two-row assertions](../../CombUnipotent/Howe/CompactAll.lean) in the missing case. |
| [#259](https://github.com/jiajunma/unipotentrepn/issues/259) | Closed | The [signed diagram](../../CombUnipotent/Howe/CompactDiagram.lean) and [compact predecessor](../../CombUnipotent/Howe/CompactPredecessor.lean) handle every suffix. The [column argument](../../CombUnipotent/Howe/CompactRecovery.lean) and [all compact steps](../../CombUnipotent/Howe/CompactTowerAll.lean) give the analytic assertions and their [completion consequences](../../CombUnipotent/Howe/CompactCompletions.lean). |
| [#270](https://github.com/jiajunma/unipotentrepn/issues/270) | Closed | [Exact-cost completions](../../CombUnipotent/Howe/HilbertCompletion.lean) recover the [compact domain](../../CombUnipotent/Howe/HilbertDomain.lean) and [all real derivatives](../../CombUnipotent/Howe/HilbertReal.lean) of the representation and contragredient. [All painted rows](../../CombUnipotent/Howe/HilbertRows.lean) and the [reduced integral pairing](../../CombUnipotent/Howe/HilbertIntegral.lean) are included. |
| [#292](https://github.com/jiajunma/unipotentrepn/issues/292) | Closed | [Polar propagation](../../CombUnipotent/Howe/PolarIntegral.lean) gives the [nonzero full row and simple integral quotient](../../CombUnipotent/Howe/PolarTower.lean). The [two-row cases](../../CombUnipotent/Howe/PolarTwo.lean) include [two noncompact members](../../CombUnipotent/Howe/PolarNoncompact.lean) for every pair of positive quaternionic signature indices and all indicated target sizes. |
| [#6](https://github.com/jiajunma/unipotentrepn/issues/6) | Closed | [Maximal subspaces](../../CombUnipotent/Orbit/MaximalIsotropic.lean), [all six signatures](../../CombUnipotent/Theory/SiegelSplit.lean) and [the Siegel stabilizer and determinant](../../CombUnipotent/Theory/SiegelSplitPlane.lean) in JAMS 6.6, including dimension zero. |
| [#7](https://github.com/jiajunma/unipotentrepn/issues/7) | Closed | JAMS 6.1 is [proved](../../CombUnipotent/Analysis/HeisenbergWeylInverse.lean) for arbitrary smooth Fréchet models of moderate growth. JAMS 6.2 has a [unique smooth extension](../../CombUnipotent/Analysis/NativeJacobiExtension.lean) on the given space, with both covers fixed and [joint smoothness in product coordinates](../../CombUnipotent/Analysis/OpenCellClosureProductSmooth.lean). See R126–R130. |
| [#9](https://github.com/jiajunma/unipotentrepn/issues/9) | Active | Counting 7.1–7.3. The [linear](../../CombUnipotent/Symmetric/MarkedLinearSum.lean) and [unitary](../../CombUnipotent/Symmetric/MarkedSheetSum.lean) orbit sums are proved. The [compact tangent obstruction](../../CombUnipotent/Symmetric/MarkedVelocityMaximum.lean) and [compact blocks](../../CombUnipotent/Symmetric/MarkedPlaneUnitary.lean) give the [compact root classification](../../CombUnipotent/Symmetric/MarkedCompactPairs.lean) for all four models. The [linear](../../CombUnipotent/Symmetric/MarkedShiftLinear.lean) and [sheet](../../CombUnipotent/Symmetric/MarkedShiftSheets.lean) calculations identify the actual shifted differential on every translate. The [simple admissible classification](../../CombUnipotent/Symmetric/MarkedSimpleClassification.lean) and [character differentials](../../CombUnipotent/Symmetric/MarkedIrrepDifferential.lean) are proved. The [integral tensor factor](../../CombUnipotent/Symmetric/MarkedMonomialPullback.lean) and the [compact averaging argument](../../CombUnipotent/Symmetric/MarkedHaarSheets.lean) hold on the line groups. [Class families](../../CombUnipotent/Symmetric/MarkedClassCoordinates.lean) agree with scalar families for every prescribed set of tests. For commutative Cartans [finite length](../../CombUnipotent/Symmetric/MarkedLengthConclusion.lean) implies finite dimension under the compact and continuity hypotheses. [Continuous lines](../../CombUnipotent/Symmetric/MarkedLineDiagonal.lean) have finite length and the prescribed weak derivatives on every collection of exponential directions. The [quotient of admissible simple objects](../../CombUnipotent/Symmetric/MarkedTopAdmissible.lean) agrees with the continuous classes. The [finite-length inclusion](../../CombUnipotent/Symmetric/MarkedLengthClassMatrix.lean) is bijective on simple classes on every matrix chart, including the determinant cover. The [full coset chart](../../CombUnipotent/Symmetric/MarkedIndexFamily.lean) transports the parameter tests through the integral and affine labels. Each integral weight occurs in a [regular tensor word](../../CombUnipotent/Symmetric/MarkedWordWeights.lean) on the full complex linear group. [Coefficient differentials](../../CombUnipotent/Symmetric/MarkedFieldCoefficient.lean) force real linearity and the Lie bracket for any representing endomorphisms. [Smooth coefficients](../../CombUnipotent/Symmetric/MarkedSmoothActionReal.lean) recover the unique real Lie action in finite dimension, naturally under pullback. [Simple topological families](../../CombUnipotent/Symmetric/MarkedTopFamilyEquiv.lean) agree with the algebraic families under automatic continuity. [Ordinary and lifted weight tests](../../CombUnipotent/Symmetric/MarkedTopFamilyRegular.lean) supply continuity and regularity in continuous inverse coordinates. [Coordinate periods](../../CombUnipotent/Symmetric/MarkedAxisWeights.lean) give the integral upper bound for every triangular weight under the coefficient derivative hypothesis. The [linear and unitary](../../CombUnipotent/Symmetric/MarkedChartLinear.lean) and [sheet](../../CombUnipotent/Symmetric/MarkedChartSheets.lean) equivalences identify the actual class families with their ordinary or genuine factors, including the inverse and every representative action. [Scalar differentials](../../CombUnipotent/Symmetric/MarkedScalarLieAction.lean) through a surjective real Lie map recover the complex Lie action in finite dimension. [Smooth paths](../../CombUnipotent/Symmetric/MarkedPathDerivation.lean) give left invariant derivations on the full test algebra. [Eigenlines](../../CombUnipotent/Symmetric/MarkedEigenlineComparison.lean) have the same ordered weights for the diagonal group and its Lie action under coordinate differentiation. [Irreducible class triples](../../CombUnipotent/Symmetric/MarkedClassConjugacyTriple.lean) and scalar triples have equivalent conjugacy tests at all translates. For a compatible complex Lie isomorphism the [generator criterion](../../CombUnipotent/Symmetric/MarkedIntegrateGenerators.lean) characterizes integration. A [finite eigenbasis](../../CombUnipotent/Symmetric/MarkedIntegrateWeights.lean) gives all labels with multiplicity. [The coset comparison](../../CombUnipotent/Symmetric/MarkedMatrixCosetFamily.lean) handles all translates. [Regular entries](../../CombUnipotent/Symmetric/MarkedEntryDifferentials.lean) differentiate by a common linear form. The real equations and both test directions for a complex curve hold under the stated coefficient hypotheses. [Topological charts](../../CombUnipotent/Symmetric/MarkedTopChartSheets.lean) and [class transport](../../CombUnipotent/Symmetric/MarkedTopPullEquiv.lean) use finite simple actions and continuous lines. [Coordinate exponentials](../../CombUnipotent/Symmetric/MarkedAxisUnitOperator.lean) have the claimed coefficients. The [complexified Lie map](../../CombUnipotent/Symmetric/MarkedSettingMapKernelTest.lean) is onto with central kernel. The [unitary](../../CombUnipotent/Symmetric/MarkedSheetClassCross.lean) and [linear](../../CombUnipotent/Symmetric/MarkedLinearClassCross.lean) quotients of finite-dimensional class parameters have the scalar marking ranges. The tensor rule holds on representatives and the actions have the prescribed stabilizers. [Real coordinates](../../CombUnipotent/Symmetric/MarkedSmoothSegment.lean) determine invariant fields under a [local inverse](../../CombUnipotent/Symmetric/MarkedChartGerm.lean). [Real operator derivatives](../../CombUnipotent/Symmetric/MarkedOperatorReal.lean) follow from complex coefficient identities in finite dimension. Full analytic parameters, coherent continuation, packet comparisons and JAMS 12.5 remain open. |
| [#10](https://github.com/jiajunma/unipotentrepn/issues/10) | Proved at the specified scope | [Splitting](../../CombUnipotent/CountingProof/SplitStandard.lean), [uniqueness](../../CombUnipotent/CountingProof/SplitClass.lean), (6.23) on all ten standard spaces, the [fixed B line](../../CombUnipotent/CountingProof/TypeBLine.lean), [unitary covers](../../CombUnipotent/CountingProof/UnitaryRows.lean), [frame lift](../../CombUnipotent/CountingProof/FrameCompatibility.lean) and [metaplectic group](../../CombUnipotent/CountingProof/MetaplecticGroup.lean) with compact restriction ([#74](https://github.com/jiajunma/unipotentrepn/issues/74)). [Simultaneous linear similarity](../../CombUnipotent/CountingProof/NeutralSimilarity.lean) holds for arbitrary triples (#81). The [metaplectic product](../../CombUnipotent/CountingProof/MetaplecticRows.lean) in #75 completes C-6.9 with its two-sheeted map over the block subgroup. The [diagram eigenbasis](../../CombUnipotent/CountingProof/NeutralBasis.lean) in #82 uses the transpose for the column ranks. The [dual exponential](../../CombUnipotent/CountingProof/DualExponential.lean) in #83 is defined on every dual group in the table. [Analytic parity](../../CombUnipotent/CountingProof/AnalyticParity.lean) in #84 holds for arbitrary representative and principal triples. [Classical realization](../../CombUnipotent/CountingProof/DualClassical.lean) in #110 identifies the dual forms on the original spaces. [Triple completion](../../CombUnipotent/CountingProof/DualCompletion.lean) in #111 applies to every dual nilpotent. The [principal orbit](../../CombUnipotent/CountingProof/PrincipalOpen.lean) in #112 is realized, characterized by the power ranks and relatively Zariski open. [The orbit test](../../CombUnipotent/CountingProof/AnalyticRows.lean) and [adjoint grading](../../CombUnipotent/CountingProof/OrbitGrading.lean) complete C-2.7 in #113. [The actual parity summands](../../CombUnipotent/CountingProof/DualSummands.lean) and [their cosets](../../CombUnipotent/CountingProof/NeutralCosets.lean) give (6.12) and the residues of (6.16) in #133. The [Cartan comparison](../../CombUnipotent/CountingProof/CartanConjugacy.lean) in #134 and #135 gives [simultaneous representatives](../../CombUnipotent/CountingProof/SimultaneousLists.lean) in compatible frames. The [dominant half-neutral theorem](../../CombUnipotent/CountingProof/DominantNeutral.lean) completes C-6.6 for every allowed pair, including both metaplectic choices (C04). |
| [#753](https://github.com/jiajunma/unipotentrepn/issues/753) | Definition 6.10 compared | [Original Cartan planes](cartan-6-10.md) on all bad factors, including both covers and rank zero. The [replacement action](https://github.com/jiajunma/unipotentrepn/issues/755) remains open. |
| [#740](https://github.com/jiajunma/unipotentrepn/issues/740) | Written argument | [C-4.11](casian/README.md) on all pair classes, with the full compact group, arbitrary Borels and each two-sided ideal. [CountingLemma411](../../../sheaf/dag/nodes/CountingLemma411.json) selects the polynomial cochain and flag calculation. The existing Lean theorem still requires the coefficient input. |
| [#11](https://github.com/jiajunma/unipotentrepn/issues/11), #12–#14 | Partial | See the [proof note](../../../papers/BMSZ_annihilator_varieties.pdf) for the dependencies and the [external proof issues](issues.md#external-proof-obligations-for-counting). The [coherent equations](../../CombUnipotent/Annihilator/Coherent.lean), [Harish-Chandra primitivity](../../CombUnipotent/Annihilator/HarishPrimitive.lean) and [tensor bounds](../../CombUnipotent/Annihilator/TensorProof.lean) cover #22–#25. The [Verma basis](../../CombUnipotent/Annihilator/VermaWords.lean), [tensor identity](../../CombUnipotent/Annihilator/TensorCharacter.lean), [coherent tensor equations](../../CombUnipotent/Annihilator/VermaCoherence.lean) and [tensor existence](../../CombUnipotent/Annihilator/TensorExistence.lean) are proved. [Shifted invariance](../../CombUnipotent/Annihilator/CharacterInvariant.lean), [central trace symbols](../../CombUnipotent/Annihilator/TraceSymbol.lean) and [polarization](../../CombUnipotent/Annihilator/MixedMoments.lean) prove the [full centre theorem](../../CombUnipotent/Annihilator/CentreReduction.lean). [Wall columns](../../CombUnipotent/Annihilator/WallColumn.lean) and [Jantzen evaluation](../../CombUnipotent/Annihilator/JantzenEvaluation.lean) hold from one regular dominant value using the root test in 3.13(iii). Identification with the polynomial definition of τ is still open. Under the indicated inputs the [ideal order](../../CombUnipotent/Annihilator/ReverseOrder.lean), [real embedding](../../CombUnipotent/Annihilator/RealEmbedding.lean), [wall comparison](../../CombUnipotent/Annihilator/PairWall.lean), [first constituent](../../CombUnipotent/Annihilator/OrbitLabel.lean) and [primitive formula](../../CombUnipotent/Annihilator/PrimitiveLabel.lean) give the [AV cutoff](../../CombUnipotent/Annihilator/OrbitCut.lean). The [full Verma basis](../../CombUnipotent/Annihilator/HighestProofs.lean) and [both restrictions](../../CombUnipotent/Annihilator/NestedProof.lean) are proved. [Extremal tensors](../../CombUnipotent/Annihilator/IsolatingWeight.lean) isolate every dominant target, with the three Verma inputs still needed for [real simples](../../CombUnipotent/Annihilator/IsolatedProjection.lean). [Regular translation and (3.5)](../../CombUnipotent/Annihilator/TranslationReduction.lean) hold for integral displacements in the full weight group. [One root difference](../../CombUnipotent/Annihilator/SingleDifference.lean) detects virtual characters. [Ore localization](../../CombUnipotent/Annihilator/OreAction.lean) works on every module, with arbitrary power torsion. [Weight profiles](../../CombUnipotent/Annihilator/TwistDiscrete.lean) compute Euler characters of the supplied complexes. [Euler reflection](../../CombUnipotent/Annihilator/EulerAction.lean) uses only one supplied root complex. [Specialization](../../CombUnipotent/Annihilator/CentreSpecialization.lean) maps each highest weight cutoff onto the corresponding block at all parameters. [A nonintegral gallery](../../CombUnipotent/Annihilator/GalleryInduction.lean) reduces comparison to one reflection for an entire component. [Finite root strings](../../CombUnipotent/Annihilator/StringBounds.lean) give a generator for all inverse fractions and a finite envelope on power torsion. The finite comparison with the named special type and the individual polynomial lines remain open. [Proof obligations](issues.md#external-proof-obligations-for-counting) include the real category, multiplicities, twisting and Duflo. |
| [#8](https://github.com/jiajunma/unipotentrepn/issues/8) | Active | [JAMS A.4](../../CombUnipotent/Orbit/ParabolicLeadingQuotient.lean), [A.5](../../CombUnipotent/Orbit/ParabolicAction.lean), [A.6](../../CombUnipotent/Orbit/ParabolicLarge.lean) and [A.7](../../CombUnipotent/Orbit/ParabolicSmall.lean) are proved. R131–R137 cover 219 declarations. R138–R139 compare polynomial descent and stabilizer classes on the classical covers. R140–R144 give specialization, polynomial frames and invariant fractions over a nonempty open. R145–R146 prove descent of regular functions on homogeneous spaces, including products with an affine group. R147–R148 verify the coordinates and complex points of the classical covers. R149–R150 construct the equivariant bundles in charts. R151–R152 verify the exact equivalence and both ordered groups. R153 links the comparison to #56. R154–R156 verify the admissibility test and the independence of the line classes for [#132](https://github.com/jiajunma/unipotentrepn/issues/132). [#89](https://github.com/jiajunma/unipotentrepn/issues/89) is complete. R157–R158 identify all admissible bundles as lines and compare the monoids. R159 verifies (9.16) on the bundle classes and their spans. R160–R161 prove Lemma 8.23 and preservation of nonnegative sums on the geometric groups. R162–R165 prove Proposition 9.4 for all six types and identify the determinant twists on either side. R166–R167 construct the actual covers, changes of vacuum and fixed geometric lifts of (4.22). R168 verifies all three initial characters and their marks. R169 proves the marked recursion for every painting including the zero-rank lift. R170–R171 complete #162 with Corollary 8.24 and Proposition 4.10 for the actual geometric recursion, including the weak ranks. R172 identifies the outer determinant and the analytic prediction on the geometric label map. R173 proves Proposition 4.11 and computes the cardinality of (4.8). R174 proves the two recovery statements, including both boundary descents, completing #163. R175 verifies the full rank criterion, its transfer to orbit bundles and the quotient bound. R176 proves conservation and reduces detection to two-step incidence. R177 constructs the signed targets in all six types. R178 supplies all the required incidence and rank conditions. R179 proves JAMS Lemma 10.4 for arbitrary effective subcycles. R180 provides the canonical covers and proves detection and monotonicity for the full integral comparison, completing #164. Its two upper estimates and the summed weak identity remain separate. R181 identifies both extensions and proves the conditional support bounds. R182 supplies the precise external statements (#222 and #223) and derives the matrix variety equality from them. R183 verifies the registered application of A-4.6. The two external proofs remain open. [#218](https://github.com/jiajunma/unipotentrepn/issues/218) is complete for the application. See #12 for the other ideal comparisons. [#17](https://github.com/jiajunma/unipotentrepn/issues/17) tracks A.3 and the wavefront comparison. |
| [#49](https://github.com/jiajunma/unipotentrepn/issues/49), [#151](https://github.com/jiajunma/unipotentrepn/issues/151) and [#190](https://github.com/jiajunma/unipotentrepn/issues/190) | Natural-language proof | [P1–P7](ac/annihilator.md) prove the full-isometry comparison, including the two-coordinate normalization in #302 and the application of #299. The classical Lean obligations #300–303 remain distinct from the general connected result #140. |
| [#356](https://github.com/jiajunma/unipotentrepn/issues/356) and [#357](https://github.com/jiajunma/unipotentrepn/issues/357) | Natural-language calculations | [T1–T6](ac/doubling.md) compute both lifts in (4.9) and derive the four identities of 10.5 from D5, including the reflection summands. [T7](ac/doubling.md#t7-sizes-below-the-doubling-range) proves 10.2 for the zero joint spaces. The direct rank comparison and these small cases await Lean implementation. |
| [#264](https://github.com/jiajunma/unipotentrepn/issues/264), [#346](https://github.com/jiajunma/unipotentrepn/issues/346), [#348](https://github.com/jiajunma/unipotentrepn/issues/348), [#342](https://github.com/jiajunma/unipotentrepn/issues/342) and [#343](https://github.com/jiajunma/unipotentrepn/issues/343) | Natural-language identification | [V1–V7](ac/passage.md) derive the algebraic action on the given compact-finite vectors, identify the Fock image, prove equality of the two relation spaces and give the pure tensor formulas and surjectivity for both analytic maps. V4 corrects the component qualification in AC02. This supplies mathematical proofs for the inputs of the [graded comparison](../../CombUnipotent/AC/QuotientBound.lean), with formal status tracked separately. |
| [#362](https://github.com/jiajunma/unipotentrepn/issues/362) | Alternative natural-language proof | [J1–J6](ac/regular.md) handle nilpotent base changes at the top, fixed and moving targets, and evaluation of all reduced layers. The existing verified reducedness calculations remain valid. The strengthening to arbitrary nilpotent bases is a separate task. |
| [#363](https://github.com/jiajunma/unipotentrepn/issues/363) and [#364](https://github.com/jiajunma/unipotentrepn/issues/364) | K1, K3 and the degree convention proved | [AC38](../src/chapters/ac_local_strictness.tex) proves the filtered cokernel theorem for arbitrary torsion orders and all integer levels. The natural-language argument [K1–K5](ac/strictness.md) proves the algebraic equality in 8.16 and 8.17 for regular descent with excess at most one, including nonreduced input. The last example shows strict inequality at excess two. No change to the Lean scope of either theorem or to the analytic hypotheses of 10.2. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) and [#16](https://github.com/jiajunma/unipotentrepn/issues/16) | Natural-language proof of 10.6 and 10.2 | [E1–E6](ac/equality.md) identify the analytic comparison of 7.12 at the corrected margins, prove the rank bound on the smaller quotient and compare both sums to signed induction. The final strong comparison uses detection and effectivity. The [formal status](entries.tsv) of the composite and of the direct induction proof remains conditional. |
| [#8](https://github.com/jiajunma/unipotentrepn/issues/8), [#159](https://github.com/jiajunma/unipotentrepn/issues/159)–[#162](https://github.com/jiajunma/unipotentrepn/issues/162) | Natural-language proof | [M1–M5](ac/marks.md) give the primitive group calculation, the determinant identity and the corrected marked transfer. The proof distinguishes the Lie character from its extensions to the full stabilizer. The existing verified scopes in 8.22–8.24 and 9.2–9.4 are unchanged. |
| [#368](https://github.com/jiajunma/unipotentrepn/issues/368) and [#361](https://github.com/jiajunma/unipotentrepn/issues/361) | Natural-language proof | [H1–H7](ac/histories.md) derive the full, integral and algebraic cycle of each good-parity history from the actual growth estimates and [10.2](ac/equality.md). H6 computes both metaplectic parity spaces directly. The vanishing obtained on the projection kernels is at the specified top orbit. 5.1(a), the general visibility assertion of 10.8 and packet exhaustion remain separate. |
| [#16](https://github.com/jiajunma/unipotentrepn/issues/16), [#49](https://github.com/jiajunma/unipotentrepn/issues/49), [#137](https://github.com/jiajunma/unipotentrepn/issues/137) and [#149](https://github.com/jiajunma/unipotentrepn/issues/149) | Natural-language proof | [B1–B7](ac/cycles.md) connect the actual affine slice, good filtrations, equivariant bundle fibres, generic lengths and both supports. B7 proves the top-cycle criterion given the annihilator comparison of P1–P7. The projection to a prescribed central character is independent of this argument. |
| [#377](https://github.com/jiajunma/unipotentrepn/issues/377) | Natural-language proof | [I1–I5](ac/insertion.md) extend 9.5 to arbitrary insertion depth. The inverse power pairing forces the flags over a local ring. One pair of cyclic modules covers both exceptional blocks. [#378](https://github.com/jiajunma/unipotentrepn/issues/378) tracks the application to character blocks in Counting. No formal verification status changes. |
| [#378](https://github.com/jiajunma/unipotentrepn/issues/378) and [#15](https://github.com/jiajunma/unipotentrepn/issues/15) | Natural-language proof | [F1–F6](ac/blocks.md) apply the AC calculation to the actual linear induction in Counting §§2.4 and 2.6. [M1–M6](parabolic/mixed.md) add the written rank and plane arguments to SHEAF, including the real form and both orientations. Uses the project proofs of the mixed BV identity and 2.17. Gives the oriented upper bound on every constituent, individual ranks in 9.3 and the compact multiplicity-one test. Separation and exhaustion remain independent. |
| [#384](https://github.com/jiajunma/unipotentrepn/issues/384) | Natural-language proof | [U1–U4](ac/euler.md) give the half-dimension estimate of the central trace argument by polynomial localization and a Weyl algebra exchange. [I172–175](ac/coordinate-derivations.md) identify the conormal space by cutting with dualized tangent fields. The last layer may come from a nonreduced cyclic module. [#382](https://github.com/jiajunma/unipotentrepn/issues/382), [#383](https://github.com/jiajunma/unipotentrepn/issues/383), [#385](https://github.com/jiajunma/unipotentrepn/issues/385) and [#386](https://github.com/jiajunma/unipotentrepn/issues/386) track the other steps for JAMS 10.8. |
| [#382](https://github.com/jiajunma/unipotentrepn/issues/382) and [#644](https://github.com/jiajunma/unipotentrepn/issues/644) | Verified normalized trace | [Z1–Z3](ac/trace.md) give the invariant projection, vanishing on proper ideals over the prescribed character, the finite character calculation and the [coefficient identity at every complex parameter](../../CombUnipotent/Howe/WeylAlternant.lean). The [list formulas](../../CombUnipotent/Howe/WeylListTrace.lean) use the actual full-group kernel, including the two extensions in type D. See THBU, THBV and TWC. The Z4 determinant expansion and the pole estimate for [#385](https://github.com/jiajunma/unipotentrepn/issues/385) remain separate. |
| [#383](https://github.com/jiajunma/unipotentrepn/issues/383) | Natural-language proof | [Q1–Q4](ac/shift.md) convert the leading term to an invariant vector annihilated by the initial ideal. In combination with U4 this gives a dimension bound for each allowable shift. [E1–E3](parabolic/trace.md) give the SHEAF proof through HalfNeutralDimension, retaining both type D extensions and the product case. |
| [#385](https://github.com/jiajunma/unipotentrepn/issues/385) and [#386](https://github.com/jiajunma/unipotentrepn/issues/386) | Natural-language proof, partial in Lean | [L1–L5](ac/order.md) and [N1–N5](ac/detection.md) prove the central dimension lower bound in all ordinary and metaplectic rows, the two growth estimates, the two conclusions of 10.8 and the test on a kernel. The dimension argument needs no maximal-ideal orbit equality. This leaves the separate upper inclusions of [#222](https://github.com/jiajunma/unipotentrepn/issues/222) and [#223](https://github.com/jiajunma/unipotentrepn/issues/223) to be proved. The [central equations](../../CombUnipotent/Howe/ProjectionEquations.lean) are now compared in Lean on the two enveloping models. [Detection](../../CombUnipotent/Howe/ProjectionVisible.lean) and [the projection](../../CombUnipotent/Howe/ProjectionKernelTest.lean) use one realization, [the dimension lower bound](../../CombUnipotent/Howe/ProjectionLower.lean) for every proper ideal over those equations, and the scalar character. See [the height-two cases](../../CombUnipotent/Howe/ProjectionTwoLower.lean) for the range without a separate point test. Construction of the general realization (#348, #379, #394), N1, #173, the general lower cycle comparison (#368) and the stable maximal ideal conclusion of 10.8 remain open in Lean. |
| [#324](https://github.com/jiajunma/unipotentrepn/issues/324), [#327](https://github.com/jiajunma/unipotentrepn/issues/327) and [#173](https://github.com/jiajunma/unipotentrepn/issues/173) | Verified on normalized real charts | [O1–O6](ac/oscillator.md) and [the proof guide](HOWE.md) give the steps. The [weak derivatives](../../CombUnipotent/Howe/WeylActualImages.lean) have the two [full invariant images](../../CombUnipotent/Howe/WeylCatalog.lean) of #324. [Adapted triangle tests](../../CombUnipotent/Howe/JointActual.lean) in both orders give #327. [Full isometry comparison](../../CombUnipotent/Howe/CenterSignatures.lean) gives [#466](https://github.com/jiajunma/unipotentrepn/issues/466), including rank zero and the even orthogonal plane. THBFHI supersedes the catalog paths in THBFG. THBJK replaces the transfer field and rechecks the affected applications. |
| [#399](https://github.com/jiajunma/unipotentrepn/issues/399), [#400](https://github.com/jiajunma/unipotentrepn/issues/400), [#222](https://github.com/jiajunma/unipotentrepn/issues/222) and [#223](https://github.com/jiajunma/unipotentrepn/issues/223) | Natural-language proof | [W1–W6](ac/witness.md) give both BV identities for the actual groups, including the mixed and nonintegral parameters. The upper bound uses signed lifts and algebraic parabolic induction. The independent lower bound is N1. The registered duality inputs in Lean remain. |
| [#405](https://github.com/jiajunma/unipotentrepn/issues/405), [#358](https://github.com/jiajunma/unipotentrepn/issues/358) and [#9](https://github.com/jiajunma/unipotentrepn/issues/9) | Natural-language proof | [A1–A6](ac/linear.md) treat the real, quaternionic and complex linear groups and both unitary groups. A5 computes the maximal ideal variety by real scalar induction. The new prose for the actual pairs is not recorded as a Lean proof. |
| [#335](https://github.com/jiajunma/unipotentrepn/issues/335) and [#689](https://github.com/jiajunma/unipotentrepn/issues/689) | Written argument | [N1–N7](parabolic/sections.md) and [JAMSInducedPairSymbol](../../../sheaf/dag/nodes/JAMSInducedPairSymbol.json) give both localized axes on actual normalized pairs and on the given extension. [U1–U5](parabolic/one-plane.md) prove the annihilator bound and all special lengths. The [JAMSProposition95](../../../sheaf/dag/nodes/JAMSProposition95.json) proof uses both central parts and the corrected odd row. [ParabolicPlaneCycle](../../../sheaf/dag/nodes/ParabolicPlaneCycle.json) gives the stronger stabilizer formula under #347. The Lean registrations are unchanged. |
| [#692](https://github.com/jiajunma/unipotentrepn/issues/692) | Written argument | [V8–V9](parabolic/doubling.md) and [JAMSProposition105](../../../sheaf/dag/nodes/JAMSProposition105.json) use the quotient in (4.18) on every fibre and identify the normalized induction for all four equalities. They also give the detection argument of [10.4](../../../sheaf/dag/nodes/JAMSLemma104.json). This establishes a written route independently of the outstanding Lean premises in #17. |
| [#712](https://github.com/jiajunma/unipotentrepn/issues/712) | Written argument | [C-3.4–3.6](joseph/weights.md) and [the DAG](../../../sheaf/dag/nodes/CountingLemma36.json) give the shifted central character, distinct-orbit shifts, nonintegral root operator and the inverse comparison. This verifies neither a Lean declaration nor the general change of realization in C-3.7. |
| [#72](https://github.com/jiajunma/unipotentrepn/issues/72) | Written argument | [D1–D7](joseph/cone.md) and [JosephDuflo](../../../sheaf/dag/nodes/JosephDuflo.json) give the written proof including #99 and #100 for ordinary Verma modules. The projective lift gives the quotient equality for all exact-block ideals. The existing verified restrictions retain their stated scope. |
| [#719](https://github.com/jiajunma/unipotentrepn/issues/719) | Written argument | [T1–T7](joseph/tests.md) give the common matrix test, Verma embeddings, survival and [the two directions of the ideal order](../../../sheaf/dag/nodes/CountingLemma319.json) for the actual live labels. The same words give [C-4.1](../../../sheaf/dag/nodes/CountingTheorem41.json) and C-4.4 on the full pair. This written proof uses positive-root descent before polynomial factorization. |
| [#741](https://github.com/jiajunma/unipotentrepn/issues/741) | Written argument | [R1–R7](casian/families.md) and [the SHEAF map](../../../sheaf/dag/nodes/CountingProposition410.json) give the corrected C-4.9 and the composition for C-4.10. They also give all-parameter matching, stability, block finiteness and uniqueness of the double cell for the simple pair basis. The parameter realization in (4.4) and Lean comparison remain separate. |
| [#800](https://github.com/jiajunma/unipotentrepn/issues/800) | Written argument | [Polynomial lines](joseph/lines.md) and [inverse conjugacy](joseph/duality.md) prove the written harmonic factorization, independence, equality test at arbitrary dominant weights, intrinsic least-degree image and full bimodule formula. [JosephPolynomialBasis](../../../sheaf/dag/nodes/JosephPolynomialBasis.json) uses the least-degree type. Comparison to the independent Lusztig and Springer definitions and the Lean applications are distinct checks. |
| [#140](https://github.com/jiajunma/unipotentrepn/issues/140) | Written argument | [O1–O9](joseph/orbits.md) and [the connected-orbit proof](../../../sheaf/dag/nodes/JosephSingleOrbit.json) include both dimension bounds for #141 and the generic-length numerator for #175. The first Cartan factor is a common nonzero vector for the two spaces in #723. Identifying the orbital representation in #176 is a separate step. |
| [#176](https://github.com/jiajunma/unipotentrepn/issues/176) | Written argument | [Flag pairs](joseph/flags.md), [the two operators](joseph/operators.md) and [orbit filtration](joseph/springer.md) prove the [polynomial Springer assertion](../../../sheaf/dag/nodes/PolynomialSpringer.json) and identify the support orbit with the [intrinsic first constituent](../../../sheaf/dag/nodes/CountingProposition326Intrinsic.json). This includes central summands, singular evaluations and nonconnected stabilizers. The independent special representation comparison belongs to #721. These are written proofs, with no new kernel replay. |
| [#721](https://github.com/jiajunma/unipotentrepn/issues/721) | Written argument | [The deformed projective comparison](joseph/deformation.md) proves the [column calculation](../../../sheaf/dag/nodes/SoergelCompletedColumn.json) over each actual integral group. The one-wall calculation determines the congruence to first order. The graded comparison is a further step. No Lean replay is recorded here. |
| [#720](https://github.com/jiajunma/unipotentrepn/issues/720) | Written argument | [Graph flags](joseph/hecke.md) and [the absolute sign rule](joseph/lefschetz.md) compute the [actual columns](../../../sheaf/dag/nodes/JosephGradedColumn.json). The longest coefficient and the two dual bases then give [C-3.21](../../../sheaf/dag/nodes/CountingProposition321.json) for every integral group. This is a written argument. No kernel evidence is asserted. |
| [#800](https://github.com/jiajunma/unipotentrepn/issues/800) | Written argument | [The local form argument](joseph/local.md) proves [nonvanishing of the minimal pairing](../../../sheaf/dag/nodes/SoergelFirstPairing.json) on the identity graph by simultaneous one- and two-graph tests. This is one step toward the independent degree comparison in #721. The Lean targets are unchanged. |
| [#721](https://github.com/jiajunma/unipotentrepn/issues/721) | Written argument | [V1–V6](joseph/relative.md) prove the [relative sign rule](../../../sheaf/dag/nodes/SoergelRelativeHodge.json) on the multiplicity spaces for all pairs and the required triples. The comparison with the generic degree of the Hecke character is a separate step. No change to Lean status. |
| [#800](https://github.com/jiajunma/unipotentrepn/issues/800) | Written argument | [U1–U5](joseph/leading.md) and [X1–X5](joseph/special.md) identify the special type by the order of the generic degree. The written proofs of [C-3.22](../../../sheaf/dag/nodes/CountingProposition322.json), [C-3.24](../../../sheaf/dag/nodes/CountingProposition324.json) and [C-3.26](../../../sheaf/dag/nodes/CountingProposition326.json) now use the independent label in the entire corrected range. The formal declarations and comparisons in #721–#723 remain separate. |
| [#728](https://github.com/jiajunma/unipotentrepn/issues/728) | Written argument | [Z1–Z4](joseph/cutoff.md) prove the closed-set and strict inclusion assertions of C-3.27–3.32. [Y1–Y6](joseph/maximal.md) prove [the weighted formula](../../../sheaf/dag/nodes/CountingProposition333.json) and C-3.34–3.36 with C01 and C02. The multiplicity-one range for other constituents and the separation of distinct families require further arguments. Lean status unchanged. |
| [#731](https://github.com/jiajunma/unipotentrepn/issues/731) | Written argument | [B1–B5](joseph/signatures.md) prove [separation on classical factors](../../../sheaf/dag/nodes/CountingClassicalDescent.json), including both split representations and products. B1 gives the exhaustive reduction and the relation between sign multiplicities and the two projections. Exceptional factors and Lean checks are separate. |
| [#731](https://github.com/jiajunma/unipotentrepn/issues/731) | Written argument | [E1–E8](joseph/exceptional.md) and the [exact evaluations](joseph/exceptional.py) complete the written proof of [C-3.37](../../../sheaf/dag/nodes/CountingProposition337.json) and [C-3.38](../../../sheaf/dag/nodes/CountingProposition338.json) with [#732](https://github.com/jiajunma/unipotentrepn/issues/732). E9–E11 prove the exceptional half-neutral specialization of C01 and C02, including the nonzero minors for all flagged subsets. No Lean verification is asserted. |
| [#769](https://github.com/jiajunma/unipotentrepn/issues/769) | Written argument | [F1–F5](joseph/classical.md) prove [the two specializations](../../../sheaf/dag/nodes/CountingNeutralSimplification.json) for [#728](https://github.com/jiajunma/unipotentrepn/issues/728), [#729](https://github.com/jiajunma/unipotentrepn/issues/729) and [#750](https://github.com/jiajunma/unipotentrepn/issues/750). The real representation count also needs its weighted bound and equality criterion. Formal implementation remains open. |
| [#801](https://github.com/jiajunma/unipotentrepn/issues/801) | Written argument | [V1–V8](casian/tensor.md) apply [(C1)–(C5)](../src/chapters/written_cells.tex) to the given pairs, prove [family inclusion](../../../sheaf/dag/nodes/CountingFamilyInclusion.json), and give independent proofs of [C-4.17](../../../sheaf/dag/nodes/CountingProposition417.json) and [C-4.23](../../../sheaf/dag/nodes/CountingTheorem423.json). The restricted operations in C-4.18 and the existence of the tuple in C-4.22 are separate. No formal status changes. |
| [#749](https://github.com/jiajunma/unipotentrepn/issues/749) | Written argument | [N1–N8](casian/counts.md) give [weighted equality](../../../sheaf/dag/nodes/CountingTheorem53.json), [the corrected maximal count](../../../sheaf/dag/nodes/CountingCorollary22.json) and [the input (7.2)](../../../sheaf/dag/nodes/CountingEquation72.json) for [#801](https://github.com/jiajunma/unipotentrepn/issues/801). The painting evaluations in C-8.7 and all formal realization and replay tasks are separate. |
| [#844](https://github.com/jiajunma/unipotentrepn/issues/844) | Written argument | [P1–P6](sommers/split.md) and the [column defect](../../../sheaf/dag/nodes/SommersPrefixDefect.json) give the split formula of Sommers on good-parity Sp and SO, with the central action retained. The comparison with the canonical kernel in [#843](https://github.com/jiajunma/unipotentrepn/issues/843) is separate. No Lean verification is asserted. |
| [#843](https://github.com/jiajunma/unipotentrepn/issues/843) | Written argument | [A1–A4](sommers/degrees.md) prove the [generic order](../../../sheaf/dag/nodes/SommersGenericOrder.json) for the Springer kernel test from ordinary branching and the identity-coefficient trace. Includes the restriction to both split D labels. The correspondence with local systems is a separate step. No formal status changes. |
| [#843](https://github.com/jiajunma/unipotentrepn/issues/843) | Written argument | [G1–G5](sommers/restriction.md) give [the geometric branching rule](../../../sheaf/dag/nodes/SommersBitRestriction.json) at every admissible partition encountered in restriction. The proof uses the top operator and regular bimodule of S6–S10 with the original stabilizer signs. No formal status changes. |
| [#842](https://github.com/jiajunma/unipotentrepn/issues/842) | Written argument | [G1–G5](sommers/restriction.md) and [K1–K5](sommers/kernel.md) derive the ordinary signed labels, then identify the characters of equal generic order on good partitions using [A1–A4](sommers/degrees.md). The kernel equals the equality set in [P1–P6](sommers/split.md) and the column calculation. This completes the written [C-2.22](../../../sheaf/dag/nodes/CountingRemark222.json) comparison for the non-metaplectic groups, including the actual determinant relation. No Lean verification. |
| [#735](https://github.com/jiajunma/unipotentrepn/issues/735) | Written argument | [L1–L6](casian/coordinates.md) and [W1–W7](casian/cross.md) give a basis by nilradical indices and compute [the sign induction of C-4.5](../../../sheaf/dag/nodes/CountingTheorem45.json) for all the pair groups in §4. The real-root calculation includes the conjugation on component types. The argument does not use an identification with distribution characters of standard modules. The Lean equivalence, indices and restriction to callers still require verification. |
| [#775](https://github.com/jiajunma/unipotentrepn/issues/775) | Written argument | [I1–I6](counting/labels.md) give the strip rule, choice of half at the diagonal, actual support, special member, connected Springer comparison, column union and ordered inductions in C-8.3–8.4. Uses C02 and C05. The painting multiplicities and Lean comparisons are separate. |
| [#759](https://github.com/jiajunma/unipotentrepn/issues/759) | Written argument | [T1–T5](counting/blocks.md) and [the marked Cartan chapter](../src/chapters/written_cartans.tex) give C-6.3, C-6.6 and corrected C-6.11–13, including the paired factors, and apply [C-4.5](../../../sheaf/dag/nodes/CountingTheorem45.json) to prove C-6.15. The comparison of the normalized bases in C-6.14 is separate. This is written work only. |
| [#774](https://github.com/jiajunma/unipotentrepn/issues/774) | Written argument | [Cartan induction](counting/cartans.md) gives the written coherent representation calculations in #761–763 and #773–774. [CountingBilinearSigns](../../../sheaf/dag/nodes/CountingBilinearSigns.json) separates the two even operations at every rank. This is a calculation of modules and leaves the based comparison and Lean declarations separate. |
| [#777](https://github.com/jiajunma/unipotentrepn/issues/777) | Written argument | [Painted pairs](counting/paintings.md) supplies the written proofs in #776, #777 and #784. [CountingTheorem227](../../../sheaf/dag/nodes/CountingTheorem227.json) uses the corrected integral support, full Cartan terms and the explicit inverse exchanges. The proof does not assume JAMS 3.14 or a based comparison of cells. The Lean targets are unchanged. |
| [#764](https://github.com/jiajunma/unipotentrepn/issues/764) | Written argument | The [matching modules](counting/type-a.md) and [linear packet map](counting/linear.md) prove the written C-7.4, C-7.6, C-2.12, C-2.15 and C-9.2. [CountingEquation711](../../../sheaf/dag/nodes/CountingEquation711.json) and [CountingTheorem215](../../../sheaf/dag/nodes/CountingTheorem215.json) include the counts in (7.11) and (7.15). The distributional map and the unitary induction bijection are separate targets. No additional Lean checks are claimed. |
| [#780](https://github.com/jiajunma/unipotentrepn/issues/780) | Written argument | [Entirely bad induction](counting/bad.md) gives the complete written C07 argument on the indicated pairs. The proof uses the actual central value, the [constituent bound](../../../sheaf/dag/nodes/CountingBadConstituents.json), compact multiplicities and the two packet counts. Mixed induction and the Lean declarations are separate. |
| [#767](https://github.com/jiajunma/unipotentrepn/issues/767) | Written argument | [H1–H8](counting/unitary.md) and the written DAG give the algebraic A08 construction, unique signed lines, the complex linear singleton and the full normalized induction bijection of C-7.7 and C-2.16. The count uses (7.15). The distributional assertion (7.12) and the construction of the positive forms are separate. No Lean changes. |
| [#410](https://github.com/jiajunma/unipotentrepn/issues/410) | Written argument | [D1–D6](counting/positive.md) and chapter 35 give the two Hilbert integrals, their orthogonal sum and nonvanishing in each prescribed signature in the written DAG. JAMSTheorem125 includes comparison on the actual Schwartz recursion. JAMSTypeAUnitarity realizes the four type A rows of A-2.1. No Lean evidence changed. |
| [#743](https://github.com/jiajunma/unipotentrepn/issues/743) | Written argument | [E1–E7](joseph/edges.md) and [E8–E14](joseph/branching.md) prove C-4.18 in the written DAG for the stated factors, including the four-node operators, both D halves, products and the ambient left cells. This argument is independent of the pair proof of C-4.17. The structural checks do not certify a Lean theorem. |
| [#49](https://github.com/jiajunma/unipotentrepn/issues/49) | Written argument | [W1–W6](lifts/quotients.md) apply the pair support comparison in both directions, construct the corrected Schwartz action, transport the weighted filtration, and compute the four losses of (10.2) in [ACV7](../../../sheaf/dag/nodes/ACV7.json). The two analytic projections use the smooth modules and the convergent integral in their given domains. The lower estimate in #693 is a separate step. No change to replay status. |
| [#810](https://github.com/jiajunma/unipotentrepn/issues/810) | Written argument | [F1–F3](lifts/forms.md) and [JAMSGivenPositive](../../../sheaf/dag/nodes/JAMSGivenPositive.json) give the compact projection and integration argument of #808–#810 for the ten rows. [PositiveRadicalComparison](../../../sheaf/dag/nodes/PositiveRadicalComparison.json) compares a given pairing on finite tensors with its two completions for #76. Positivity of the finite tensors and the positive simple forms are separate premises here. No change to replay status. |
| [#76](https://github.com/jiajunma/unipotentrepn/issues/76) | Written argument | [I1–I7](lifts/integrals.md) use F2–F3 for the prescribed left quotient. The [positivity proof](../../../sheaf/dag/nodes/JAMSTheorem615.json) includes the equality in size, simultaneous approximation, rank zero and the noncompact orthogonal plane. [JAMSProposition74](../../../sheaf/dag/nodes/JAMSProposition74.json) works at the ordinary corrected thresholds. These written arguments make no nonvanishing assumption or conclusion. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Written argument | The written DAG proves the scalar decompositions, strict exact sequence, simplicity and all full-to-integral comparisons in A-7.9–10 by [S1–S6](lifts/scalar.md) and [SQ1–SQ6](ac/scalar-image.md). The compact argument applies to the specified inclusions and reciprocal transpose. No change to the separate Lean evidence. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Written argument | [B1–B5](lifts/embedding.md) prove A-7.8 and the closed image test SmoothEmbedding in the written DAG. The source need not be unitarizable and the larger action in A-7.8 need not have moderate growth. The stronger weak regularity variant has separate Lean evidence. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Written argument | The written proof [O1–O6](lifts/open.md) supplies A-6.7, A-7.1, A-7.3 and A-7.5–7 with both reciprocal maps and covers. JAMSLemma77 uses domination in the original order to retain the strict interval. JAMSTheorem75 also identifies (RB11) on compact-finite tensors. |
| [#693](https://github.com/jiajunma/unipotentrepn/issues/693) | Written argument | [D1–D6](lifts/doubling.md) and [T7](ac/doubling.md#t7-sizes-below-the-doubling-range) complete the written argument for A-10.2, A-10.6 and the corrected A-7.11–12. The ambient comparison uses both radical kernels in D3 and both determinant positions. The scalar lower lifts remain full before D5. No independence of orbital characters, unitarity of the source or transfer of ranks on arbitrary virtual classes is assumed. The Lean interfaces for the general cycle comparison remain separate. |
| [#694](https://github.com/jiajunma/unipotentrepn/issues/694) | Written argument | [K1–K5](lifts/detection.md) and [O6](ac/oscillator.md#o6-scalar-action-on-all-three-lifts) complete the written A-4.6–7, A-10.7–8 and the projection criterion ACN5. StableStrictSupport uses only nilpotence of a graded kernel and injective multiplication in the filtered algebra. Occurrence and simplicity of a particular lift are separate. |
| [#316](https://github.com/jiajunma/unipotentrepn/issues/316) | Written argument | [JH1–JH4](../src/chapters/written_polyhowe.tex) are in the written graph through HoweCorrespondence and HoweSimpleHead. The graph and multiplicity statement applies to all six isometry rows with all components. The head implication takes a nonzero positive quotient. This does not assert occurrence for every pair. |
| [#161](https://github.com/jiajunma/unipotentrepn/issues/161) | Written argument | [Marked lifts](ac/marks.md) in the SHEAF dependencies of ACM5, from A-8.22 through A-9.4. These nodes include the quotient on the full kernel, the cover and the independent determinant signs. No change to the checked Lean scope. |
| [#784](https://github.com/jiajunma/unipotentrepn/issues/784) | Written argument | [G1–G9](counting/descent.md) prove the descent comparisons of A-3.7–15, C-10.3–5 and C-10.8–15 with both corrections C08 and C09. They include mutual inversion on every selected orthogonal shape and primitive-form classification on the real quaternionic space. These are written dependencies. The existing Lean comparisons keep their scope. |
| [#700](https://github.com/jiajunma/unipotentrepn/issues/700) | Written argument | [P1–P5](lifts/painted.md) and the [two cuts](../src/chapters/written_tailtests.tex) in the written DAG prove A-4.10–13 on (4.22), including the precise domain of the last bit. A-11.10 is separate with A07. The packet application still needs the representation and exhaustion arguments. |
| [#695](https://github.com/jiajunma/unipotentrepn/issues/695) | Written argument | [R1–R4](lifts/tower.md) apply [the projection criterion](../../../sheaf/dag/nodes/JAMSIntegralProjection.json) to the specified nonzero occurrence, obtaining A-10.9, 5.1 and 2.5 as written proofs. The induction carries the dual test space with its topology and the half-neutral character. Packet exhaustion is a separate assertion. No extension of the recorded formal verification. |
| [#698](https://github.com/jiajunma/unipotentrepn/issues/698) | Written argument | [F0–F4](lifts/classification.md) prove the good pair classification and the packet cycle statements, A-2.4–6, 3.6, 3.16 and 5.1–3. A-3.6 follows independently of the painted tower from the fixed-signature coherent count and the elementary restriction argument. The use of reverse Howe keeps the full compact actions. The Lean comparison remains separate. |
| [#782](https://github.com/jiajunma/unipotentrepn/issues/782) | Written argument | [S0–S4](counting/mixed.md) apply the independent C-2.27 to C-2.28 (#788) and C-8.7 to the mixed flags. For every relevant input the positive induction has packet factors of multiplicity one on disjoint sets of top orbits. This proves C-9.5 and C-2.20 (#783) in the two starred cases. Distinct columns in the ordinary cases still require a separate argument. No Lean replay is asserted. |
| [#802](https://github.com/jiajunma/unipotentrepn/issues/802) | Written argument | For the ordinary mixed columns, [the split-axis filter](../../../sheaf/dag/nodes/CountingScalarAxis.json) and [sign monomials](../../../sheaf/dag/nodes/CountingSignedString.json) extract each linear label, including repeated heights. Projected traces then isolate the good simple. C-8.7 gives the opposite dimension bound. Hence the multiplicity map is invertible before using (O1). This is a written argument on the actual unitary inductions, with the split maximal D case reserved for C-9.3. |
| [#783](https://github.com/jiajunma/unipotentrepn/issues/783) | Written argument | [C-9.5](../../../sheaf/dag/nodes/CountingProposition95.json) and [C-2.20](../../../sheaf/dag/nodes/CountingTheorem220.json) now follow on the six actual pairs from the independent count and the [overlap proof](../src/chapters/written_overlap.tex). In the normal test, the inverse half modulus on the second fibre shifts a line weight by the opposite residue. Equality on the remaining finite tensor gives both support inclusions. [S5–S7](counting/mixed.md#s5-length-one-and-the-actual-inducing-pair) include the empty and maximal ends and the actual normalized sections. This route is independent of C-6.14, C-6.16 and C-9.4. Formal comparison and replay remain open. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3), [#693](https://github.com/jiajunma/unipotentrepn/issues/693) and [#695](https://github.com/jiajunma/unipotentrepn/issues/695) | Written argument for A-2.1 | [I83–87](lifts/doubled-pairs.md) and [(RB4)–(RB16)](../src/chapters/written_rallisbound.tex) give the actual integral and polynomial first classes, nonvanishing at the painted step and the positive presentation. The smaller term needs only a polynomial cover and zero top rank. The general three-lift theorem, stronger topological assertions and fixed-signature exhaustion have separate scopes. |
| [#368](https://github.com/jiajunma/unipotentrepn/issues/368), [#447](https://github.com/jiajunma/unipotentrepn/issues/447) and [#498](https://github.com/jiajunma/unipotentrepn/issues/498) | Written argument for A-2.1 | [I88–92](lifts/good-records.md) and [(PT3)–(PT5)](../src/chapters/written_tailtests.tex) give the ordinary record injection and starred good exhaustion. I91 uses even rank losses on the boundary. I92 compares the two actual pairs by the lifted diagonal. The ordinary upper bound and all mixed cases are separate. |
| [#457](https://github.com/jiajunma/unipotentrepn/issues/457), [#461](https://github.com/jiajunma/unipotentrepn/issues/461), [#496](https://github.com/jiajunma/unipotentrepn/issues/496) and [#498](https://github.com/jiajunma/unipotentrepn/issues/498) | Written induction step for A-2.1 | [I93–102](lifts/ordinary-descent.md) use the coupled simple, maximal position ranks and the actual unused reflection. At a tie the [two charts](ac/rectangular.md) and [formal rotation](ac/rotation.md) distinguish the rank sums. Exhaustion for the shorter ordered orthogonal packets is an explicit hypothesis of I102. |
| [#462](https://github.com/jiajunma/unipotentrepn/issues/462), [#472](https://github.com/jiajunma/unipotentrepn/issues/472), [#474](https://github.com/jiajunma/unipotentrepn/issues/474), [#497](https://github.com/jiajunma/unipotentrepn/issues/497) and [#498](https://github.com/jiajunma/unipotentrepn/issues/498) | Written argument for A-2.1 | [I103–109](lifts/orthogonal-return.md) compare the transverse pair, remove a determinant bit only at a saturated rank and inject each finite list into the shorter records with permitted twists. I109 discharges the shorter hypotheses of I102 and I108 by simultaneous induction. This supplies good exhaustion, with I92 for the starred rows. Mixed parity is separate. |
| [#627](https://github.com/jiajunma/unipotentrepn/issues/627), [#628](https://github.com/jiajunma/unipotentrepn/issues/628), [#642](https://github.com/jiajunma/unipotentrepn/issues/642), [#650](https://github.com/jiajunma/unipotentrepn/issues/650) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I110–117](lifts/mixed-operators.md) give the operator kernel, simple recovery and last plane for a full mixed flag. One pair gives a direct isometric realization after pulling back the norm. This inclusion alone proves neither simplicity of the full induction in #642 nor the sharp multi-pair bound. |
| [#629](https://github.com/jiajunma/unipotentrepn/issues/629), [#649](https://github.com/jiajunma/unipotentrepn/issues/649) through [#653](https://github.com/jiajunma/unipotentrepn/issues/653), [#802](https://github.com/jiajunma/unipotentrepn/issues/802) and [#322](https://github.com/jiajunma/unipotentrepn/issues/322) | Written argument for A-2.1 | [I118–125](lifts/mixed-cuts.md) verify the nonzero relative sections and the two rank tests. [I126–133](lifts/mixed-plane.md) exclude crossings, inject arbitrary separated lists into $bh$ labels, and give the positive columns at that same full-group ideal. I133 requires a separate independence proof for $bh>1$. |
| [#322](https://github.com/jiajunma/unipotentrepn/issues/322), [#782](https://github.com/jiajunma/unipotentrepn/issues/782) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I134–145](lifts/full-axes.md) supply independence for I133 on the full groups. [Trace sums](../../../sheaf/dag/nodes/UnitaryTraceSeries.json) and [compact test approximation](../../../sheaf/dag/nodes/UnitaryCompactTests.json) justify the limit in I135. Restriction to separated bands keeps whole quaternionic lines. After compact averaging the projected central equation has no even integral root in the log coordinate. The real test reads signed counts even at a maximal orthogonal plane. Both end by finite compression on the residual group. Only the constructed positive actions enter the trace argument. General character regularity, simplicity of the individual inductions and the formal target are separate. |
| [#809](https://github.com/jiajunma/unipotentrepn/issues/809), [#810](https://github.com/jiajunma/unipotentrepn/issues/810) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I146–153](lifts/one-coordinate.md) give the first output on the smooth domain, the one-scale resolvent estimate on each finite span and a single continuous coefficient detecting equivariance on the given action. I153 checks the scalar equations on positive summands separately. [F7–8, F14–16 and I168–171](lifts/common-observation.md) check the finite image condition for abstract tests, height one on the compact group, the lifted paths and all dyadic scales in [the path estimate](../../CombUnipotent/Unitary/UFCompactPathBound.lean). I146–147 use submultiplicativity at the translated argument for the upper bound. The [first-output implication](../src/chapters/uf_output.tex) and path estimate still require the actual data in Lean. |
| [#2](https://github.com/jiajunma/unipotentrepn/issues/2), [#76](https://github.com/jiajunma/unipotentrepn/issues/76), [#695](https://github.com/jiajunma/unipotentrepn/issues/695) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I154–159](lifts/same-integral.md) use (PI7)–(PI9) on the given tensors and keep the chosen conjugate through the radical. The [convolution action](../../../sheaf/dag/nodes/UnitaryConvolutionAction.json) and [spherical tail](../../../sheaf/dag/nodes/UnitarySphericalTail.json) give a finite-cutoff proof. [XI5–7](../../../sheaf/dag/nodes/ClassicalSphericalCell.json) include the compact components and the opposite-cell density. [The filtered cokernel](../../../sheaf/dag/nodes/ACK3.json) and [the centered completion](../../../sheaf/dag/nodes/DoubledRankCompletion.json) use the actual module equations. [Growth and powers](../../../sheaf/dag/nodes/UnitaryIdealPower.json) give the [top test](../../../sheaf/dag/nodes/UnitaryOrbitTest.json) at either central convention. [The residual test](../../../sheaf/dag/nodes/UnitaryResidualSeparation.json) isolates each positive residual simple on the full preimage. [The good construction](../../../sheaf/dag/nodes/UnitaryRecordPairs.json) passes the positive test space and the prescribed annihilation through the recursion. [The scalar proof](../../../sheaf/dag/nodes/UnitaryScalarCokernel.json) uses the evaluation maps and [the smaller quotient](../../../sheaf/dag/nodes/UnitarySmallerTerm.json) on pairs. [The input comparison](../../../sheaf/dag/nodes/UnitaryTableRange.json) checks each constructor on the original action. [UH4](../../../sheaf/dag/nodes/IntegratePositivePair.json) and [I5](../../../sheaf/dag/nodes/UnitaryPolarSimple.json) use the same finite products for [#808](https://github.com/jiajunma/unipotentrepn/issues/808). This checks positivity, the order for iteration and the second ordinary pairing without requiring the comparison with an independently prescribed dual. A zero first quotient is still possible at this stage. Nonvanishing is checked by the separate signed bounds in I86–87. |
| [#689](https://github.com/jiajunma/unipotentrepn/issues/689), [#794](https://github.com/jiajunma/unipotentrepn/issues/794) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [J5, J52–57](parabolic/compact-factors.md) give the factorization on the actual groups, the full compact Jacobian and the section derivative on the concrete coefficient models. [J145–147, J27](parabolic/mp-projection.md) identify the metaplectic projection, its refinement and the single deck action. The Lean applications remain separate. |
| [#368](https://github.com/jiajunma/unipotentrepn/issues/368), [#498](https://github.com/jiajunma/unipotentrepn/issues/498) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I164–167](lifts/record-lines.md) turn multiplicity one into the actual line, prove the kernel test on each term and recover the ordered input and character bits before reverse Howe uniqueness. This uses only excess zero and the one-dimensional orthogonal complement. It adds no Lean result. |
| [#335](https://github.com/jiajunma/unipotentrepn/issues/335), [#689](https://github.com/jiajunma/unipotentrepn/issues/689), [#793](https://github.com/jiajunma/unipotentrepn/issues/793) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I160–163](lifts/doubled-ranks.md) evaluate the prescribed normalized sections and read the weak rank from one common affine lattice. The root test is per reduced layer. The support descent precedes the generic length. The applications to these actual modules remain to be formalized. |
| [#406](https://github.com/jiajunma/unipotentrepn/issues/406) and [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument for A-2.1 | [I81–82](lifts/scalar-ranks.md) identify the actual induced weak rank on each shortened signed diagram, using the primary family and the two sharp power bounds. This is the scalar block needed in I34 and I36. Identification of the full stabilizer action on a general induction remains separate. |
| [#611](https://github.com/jiajunma/unipotentrepn/issues/611) through [#615](https://github.com/jiajunma/unipotentrepn/issues/615) | Written argument for A-2.1 | [I77–80](lifts/real-cut.md) carry the two rank tests, sign and normal-basis factor through the deleted cut. [RO4–6](ac/real-flags.md), [RC1–5](ac/derivative-columns.md), [RG1–4](ac/symmetric-derivative.md) and [RW1–4](ac/marked-walks.md) now give the direct real bound in the DAG. The Lean finite product is separate from the injection on pairs. No assertion about the full induced cycle in #615. |
| [#321](https://github.com/jiajunma/unipotentrepn/issues/321) and [#565](https://github.com/jiajunma/unipotentrepn/issues/565) | Written argument | [I54–66](lifts/arrow-opens.md) give the ordered lift and both open tests. [I67–70](lifts/arrow-rank.md) obtain independent domain actions on the given module. [I71–76](lifts/unitary-upper.md) provide the injection used by I37 in both unitary rows without C-2.15. The proof of the formal packet bound remains separate. |
| [#320](https://github.com/jiajunma/unipotentrepn/issues/320) and [#562](https://github.com/jiajunma/unipotentrepn/issues/562) | Written arguments | [I42–48](lifts/open-fibre.md) give the scalar action and diagonal comparison in the quaternionic row. [I49–51](lifts/linear-columns.md) give existence and the real sign lower bound. [I52–53](lifts/signature-obstruction.md) give the two unitary obstructions. The real and unitary competitor counts are separate inputs at this step. |
| [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument | [I38–41](lifts/packet-growth.md) give both directions of the packet test after the orbit identity, including nonstable annihilators, rank detection and length. [J2](counting/linear.md) now uses this calculation at the exact character. [I178–179](lifts/finite-projection.md) use linear projection and finite generation for the symbol growth, and [I180–181](lifts/center-values.md) give the full fixed-center test before the trace calculation. [I182–185](lifts/confluent-trace.md) pass from the line moments to the pole at a single choice of phases and translations for [#385](https://github.com/jiajunma/unipotentrepn/issues/385). [I186–190](lifts/inserted-trace.md) and (NR8w) in [chapter 41](../src/chapters/written_rankclosure.tex) supply the common vector by cyclic word recursion for [#383](https://github.com/jiajunma/unipotentrepn/issues/383). L2–4 give the separate column count. [I191–194](lifts/rank-euler.md) prove the polynomial estimate for [#384](https://github.com/jiajunma/unipotentrepn/issues/384) from the local radical at maximum bracket rank. [Matrix polar decomposition](../../../sheaf/dag/nodes/UnitaryMatrixPolar.json) and [triple strings](../../../sheaf/dag/nodes/UnitaryTripleStrings.json) now replace the general group and splitting results on this path. [Product integration](../../../sheaf/dag/nodes/UnitaryProductIntegral.json) and [the full Haar factors](../../../sheaf/dag/nodes/UnitaryGroupHaar.json) are proved on the DAG for [#409](https://github.com/jiajunma/unipotentrepn/issues/409) and (PI8). [Finite regular matrices](../../../sheaf/dag/nodes/UnitaryRegularMatrices.json) and [the square identity](../../../sheaf/dag/nodes/UnitaryRegularSquare.json) prove AP4, with [the two actual source factors](../../../sheaf/dag/nodes/UnitarySplitFactors.json) for AP5. [The square average](../../../sheaf/dag/nodes/ACAD3.json) uses [the doubled action](../../../sheaf/dag/nodes/UnitaryDoubleAction.json) and [uniform density](../../../sheaf/dag/nodes/UnitarySiegelImages.json) before the separate rank test. [The actual test image](../../../sheaf/dag/nodes/UnitaryTestImage.json) and [the doubled coefficient](../../../sheaf/dag/nodes/UnitaryDoubledSelection.json) give I35, including equal widths. [Frame covariance](../../../sheaf/dag/nodes/UnitaryFlagFrames.json) and [absolute overlap](../../../sheaf/dag/nodes/ACAD4.json) justify [the open transform](../../../sheaf/dag/nodes/ACAD6.json) in (UT7). [The compact pairing rule](../../../sheaf/dag/nodes/UnitarySlotPairings.json) proves [the quadratic invariant comparison](../../../sheaf/dag/nodes/UnitaryQuadraticPowers.json) by finite matrix calculations. [Two row ranks](../../../sheaf/dag/nodes/HoweDoubleImage.json) exclude a simultaneous surjection. [V6](../../../sheaf/dag/nodes/ACV6.json) uses W4 for admissibility before passing to [the actual projections](../../../sheaf/dag/nodes/UnitaryRecordPairs.json). [Fixed-fibre evaluation](../../../sheaf/dag/nodes/UnitaryJointEvaluation.json) applies directly in J5. [The full complex invariant ring](../../../sheaf/dag/nodes/ACOC2i.json) uses the same slot calculation. [Joint regularity](../../../sheaf/dag/nodes/UnitaryJointTop.json) treats signed and ungraded source actions separately, with [OQ5](../../../sheaf/dag/nodes/OrdinaryCoupledFibre.json) on the actual two PBW parities. [Power directions](../../../sheaf/dag/nodes/UnitaryPowerDirections.json) supply the dual-number argument in Y2 and the doubled chart. No change to the verification of the formal theorem. |
| [#707](https://github.com/jiajunma/unipotentrepn/issues/707) | Written argument | [I33–37](lifts/unitary-columns.md) derive the positive unitary columns from an upper symbol estimate and the positive double (#321 and #410). [DC3a–j](../src/chapters/written_paintedcycle.tex) apply the localized rank and affine family arguments to the scalar extensions needed for the lower bound (#689 and #793). The [input comparison](lifts/theorem21-input.md), [finite tests](lifts/paired-tests.md) and [single frequency application](lifts/frequency-application.md) connect #806–810 with the original quantifiers. The [written ten-row proof](lifts/full.md) gives [A-2.1](../../../sheaf/dag/nodes/JAMSTheorem21.json) on pairs and the original action in (2.2). Occurrence of each simple in a positive column suffices. [A-2.3](../../../sheaf/dag/nodes/JAMSTheorem23.json) (#706) separately uses C-2.20 and C-2.16 for classification. [A-12.1](../../../sheaf/dag/nodes/JAMSProposition121.json) (#704) uses the exact Pfaffian branches or the two extensions of a fixed restriction. Includes the empty residual, zero space and both genuine rows. No assertion of Lean verification for these conclusions. |
| [#782](https://github.com/jiajunma/unipotentrepn/issues/782) | Written argument | The frame and coefficient steps of C-9.5 incorporate [the two local calculations](../src/chapters/written_separation.tex#L659) at a retained hyperbolic plane. No equality of the coefficient distributions and no reflection in the special group are needed. This keeps the original maximal case separate. The Lean comparison remains open. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [G1–G4](klv/domination.md) and [T1–T6](klv/sheaves.md) construct the finite covers and prove the perverse tests for C-6.14. T6 is a deduction from power isomorphisms. The actual root calculations and basis comparison are separate. No Lean verification of these steps. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [H1–H7](klv/weights.md) give (K1)–(K4) for the projective splitting and the flag weights. Only smooth sources use the harmonic decomposition. On the singular fibres use the proper diagrams of H4. Written dependency verification does not verify a Lean theorem. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [P1–P8](klv/splitting.md) apply T6 and (K1)–(K4) to prove (K5) on projective varieties, and the required splitting for a projective map with smooth quasi-projective source. The two induction indices and the smooth family argument for semisimplicity are explicit. The orbit comparison is separate. Written only. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [M1–M5](klv/graded.md) prove (K7)–(K10) by intersection over the smooth middle source. The argument uses the degree bound for maps to pass to summands and to compare different realizations. No mixed flag category is assumed. Written only. |
| [#781](https://github.com/jiajunma/unipotentrepn/issues/781) | Written argument | [Changing the parabolic](../src/chapters/written_induction.tex#L205) corrects the attempted quotient argument after (I4). The germ of a section and the moments in (I5)–(I6) give the trace identity and class equality on the full compact model. This establishes order independence. The two standard induction rules of (9.4) require the flag comparison separately. No Lean replay of the intertwiner. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [R1–R6](klv/frames.md) identify frame labels with the primed parameters, compute the two endpoint actions with the rotation test on actual group elements and prove bar compatibility on the integral partial lines. The nonintegral case and the bridge to coherent families are separate. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [S1–S4](klv/nonintegral.md) give bar compatibility on nonintegral lines, the affine exchange sign and the two-column matrix at a genuine twice-covered rotation. Comparison between different groups and with standard pairs is separate. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [C1–C4](klv/matching.md) prove the comparison of the integral and nonintegral line operators on every copy of (K23), including the circle, exchange and center tests. Uniqueness of the bar and the identification of the two bases of pairs require further arguments. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [U1–U6](klv/uniqueness.md) prove equality of bars without identifying the two closure orders. The exchange branch uses the nonzero eigenvalue (K27) and the parity obstruction (K28). This gives the based identity at the level of graded orbit symbols. Identifying the two bases with the actual pairs is separate. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [O1–O5](klv/operators.md) prove the local operator resolutions, the de Rham test on a flat bundle, finite length and exact equivariant duality, then identify the actual primed sector on frames. This handles the leading orbits. Extension across their boundaries requires the direct image calculation. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [F1–F6](klv/image.md) prove projective operator duality and analytic comparison, the generically finite trace splitting, and the two local de Rham tests across a crossing divisor. The summand is obtained on the operator side. Application to orbit inclusions is separate. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [E1–E5](klv/extensions.md) use the projective trace summand and the two boundary tests to prove exactness and the simple-object comparison. Formula (K47) proves the based map at regular points in terms of ordinary extensions. The identification with the standards of (4.4) and coherent action remains separate. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [W1–W6](klv/families.md) prove the two wall formulas on actual pair classes and the independence and equivariance of (K55). This includes the good metaplectic sign change. Identifying the particular standards in (4.4) is the remaining comparison with C-6.14. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [Z1–Z4](klv/compact.md) compare the pair coinduction and relative compact complex with the closed orbit, including the top exterior shift and full lowest compact type. Real parabolic induction from this pair is handled separately. No Lean replay. |
| [#758](https://github.com/jiajunma/unipotentrepn/issues/758) | Written argument | [Z5–Z8](klv/standards.md) prove the real parabolic comparison (K61), identify the standard and basal families by (K62) and prove [C-6.14](../../../sheaf/dag/nodes/CountingProposition614.json) on the specified primed pairs. A strict real marking fixes the convention on transport to (3.3). No Lean replay. |
| [#760](https://github.com/jiajunma/unipotentrepn/issues/760) | Written argument | [Z9](klv/standards.md#z9-specialization-at-every-weight) proves [C-6.16](../../../sheaf/dag/nodes/CountingProposition616.json) from the based map and the product stabilizer averages, including singular weights and both covering rows. No Lean replay. |
| [#781](https://github.com/jiajunma/unipotentrepn/issues/781) | Written argument | [The induction square](../src/chapters/written_induction.tex#L385) proves [C-9.4](../../../sheaf/dag/nodes/CountingLemma94.json) on the actual pair spaces. The two standards use identical split centralizers, including compact actions and kernel signs. Formula (I7) takes account of the Pfaffian when the small plane is in the opposite component. [The specialization](../../../sheaf/dag/nodes/CountingPacketSquare.json) moves the small representative so that its pullback gives the linear character. The Lean comparison remains open. |
| [#778](https://github.com/jiajunma/unipotentrepn/issues/778) | Written argument | [Product cells and packets](counting/gluing.md) prove [C-9.1](../../../sheaf/dag/nodes/CountingProposition91.json) for the actual integral group using C-4.14 and C-5.5. Only a constituent of the real cell is needed. On each singular face the two stabilizers and the two negative simple sets separate. [The second proof](../../../sheaf/dag/nodes/CountingBasedReduction.json) of C-9.5 and C-2.20 at the packet parameters composes C-9.3, C-9.1 and (9.5). The Lean identifications and fresh replay are separate. |
| [#709](https://github.com/jiajunma/unipotentrepn/issues/709) | Written argument | [The shrinking tests](wavefront/trace.md) use a weighted Hilbert norm on the given smooth action and preserve the original compact-finite pair. A Taylor expansion of the adjoint weight proves [positivity to leading order](../../../sheaf/dag/nodes/CharacterLeadingPositive.json). This supplies local estimates before proving the single-group limits and the real induction formula. No Lean replay. |
| [#286](https://github.com/jiajunma/unipotentrepn/issues/286) | Written argument | [The individual expansions](wavefront/limit.md) use real triples, the full-group action, and the measure (L2) in the sign convention of (A.1). The normal weights in (L4) give all derivatives in (L7) and the strict contraction in (L9) controls smaller strata. The normalization on a Haar chart is (L10). Applying the limit to the induction chart and comparing with a graded symbol are separate steps. No Lean replay. |
| [#765](https://github.com/jiajunma/unipotentrepn/issues/765) | Written argument | [The dimension argument](wavefront/dimension.md) proves [P11](../../../sheaf/dag/nodes/CharacterHalfNeutralSupport.json) for unitary actions with the invariant half-neutral character and the specified annihilator bound. The estimate counts translates on the tangent grid before counting polynomial jets. A separate calculation must identify which real top orbits occur for each pair. No Lean replay. |
| [#709](https://github.com/jiajunma/unipotentrepn/issues/709) | Written argument | A-A.1–3. [M1–M8](wavefront/induction.md) prove JAMSTheoremA3 with the full real fibre cardinality (M4). RealInducedIndexCorrection gives the obstruction to one index on unrestricted disconnected groups. CharacterSectionTrace and CharacterInductionLimit derive the trace identity and degree shift with the common densities from the given action. This is a written distributional proof. The earlier Lean comparisons keep their recorded inputs. |
| [#8](https://github.com/jiajunma/unipotentrepn/issues/8) | Written argument | A-A.4–7 and A-9.1. [W1–W8](wavefront/planes.md) match the full flag fibre of M3 with the centralizer indices in the real block proofs. The nodes JAMSPropositionA4 through JAMSPropositionA7 and JAMSRealSignedStrings give the written orbit arguments. JAMSInducedRealCycle computes the real coefficients for the extension used at A-9.5. No change to the Lean evidence or reliance on a wavefront comparison in the direct AC proof. |
| [#765](https://github.com/jiajunma/unipotentrepn/issues/765) | Written argument | C-7.5. [D1–D6](wavefront/quotient.md) give the integrated estimate on the entire preceding Hilbert space. UnitaryQuotientTrace proves (D9) from the weak oscillator average (D8). UnitaryTraceTail controls the discarded part by compact derivatives. The identification of the actual tests with such averages is a separate step. |
| [#765](https://github.com/jiajunma/unipotentrepn/issues/765) | Written argument | C-7.5. [E1–E7](wavefront/weyl.md) give the full-rank oscillator tests including the operator identity UnitaryExactAverage, the two trace norm cutoffs and UnitaryTwoLimits. A comparison of the right sides of (E14) still requires the dimension and real reduction calculation. |
| [#765](https://github.com/jiajunma/unipotentrepn/issues/765) | Written argument | C-7.5. [F1–F5](wavefront/unitary.md) complete the written distributional argument at every good unitary signature and sector. CountingTheorem75 proves the equalities in (7.11), identifies the unique real orbit closure and gives the bijection (7.12). The argument uses the positive histories, their actual trace tests (E14) and the independent dimension exclusion (P11). It requires no Schmid–Vilonen comparison. Translation and replay of the new argument remain open. |
| [#765](https://github.com/jiajunma/unipotentrepn/issues/765) | Written argument | C-7.8. [R1–R3](wavefront/mixed.md) prove the mixed wavefront list in both sectors directly from the good real orbit and the flag degree. CountingRemark78 gives (R3) and the single-orbit criterion. The equality in C-7.7 on pairs is unchanged. |
| [#786](https://github.com/jiajunma/unipotentrepn/issues/786) | Written argument | [P1–P4](counting/parity.md) give C-2.4–7 for the group itself and all ten rows. The SHEAF statements retain the distinction between C-2.5 on the general group and the verified matrix or abstract-data results. No change in Lean scope. |
| [#743](https://github.com/jiajunma/unipotentrepn/issues/743) | Written argument | [Q1–Q4](joseph/equal-degree.md) prove the analogues of (4.16) and C-4.18 using additional simple moves filtered by the common annihilator dimension, including all exceptional factors. This leaves the prescribed restricted list in C-4.18 unchanged. No new Lean verification. |
| [#821](https://github.com/jiajunma/unipotentrepn/issues/821) | Written argument | [F1–F8](counting/conventions.md) cover the stated reading entries. In particular the second proof of (3.9) uses the individual regular block and T5 in K1. No dependency on C-3.6 is needed in C-3.7. The existing Lean scopes are unchanged. |
| [#735](https://github.com/jiajunma/unipotentrepn/issues/735) | Written argument | [C-4.3](casian/final.md) and [CountingFinalCharacters](../../../sheaf/dag/nodes/CountingFinalCharacters.json) give the corrected bijection by ordinary regular sections, descent along one simple root, and triangularity. The unmodified sign assertion fails on covers in H12. The Lean comparison remains open. |
| [#782](https://github.com/jiajunma/unipotentrepn/issues/782) | Written argument | The [common limit](../../../sheaf/dag/nodes/CountingSignedString.json) in the written C-9.5 separation argument now includes the order of operations and compact residual tests. [Independent columns](../../../sheaf/dag/nodes/CountingIndependentColumns.json) retains the finite Vandermonde test as well. This changes no Lean status. |
| [#415](https://github.com/jiajunma/unipotentrepn/issues/415), [#17](https://github.com/jiajunma/unipotentrepn/issues/17) and [#347](https://github.com/jiajunma/unipotentrepn/issues/347) | Natural-language proof | [Y1–Y8](ac/minors.md) obtain the parabolic support and classes at arbitrary depth on a finite lattice. The exceptional chart adjoins one divided coordinate. This omits the incidence and completion steps of the first proof. |
| [#406](https://github.com/jiajunma/unipotentrepn/issues/406) | Natural-language proof | [AI1–AI6](ac/type-induction.md) prove the full real parabolic formula for joint bounded type A modules and the signed support criterion in the unitary case. [L1–L4](parabolic/linear.md) give the SHEAF comparison with the actual normalized pair, including the cover, specialization and annihilator bound. A2 now records the conversion between kernel and generator signs. No change to Lean status. |
| [#407](https://github.com/jiajunma/unipotentrepn/issues/407) | Natural-language proof | [AH1–AH7](ac/hom.md) prove the full algebraic unitary step, the central shift, one admissible line on each good orbit, and the A08 obstruction. Smooth identification remains separate. |
| [#663](https://github.com/jiajunma/unipotentrepn/issues/663) | Verified algebraic actions | [AH1, (14)](ac/hom.md#ah1-the-convention-including-both-compact-groups) holds for arbitrary sizes. [The comparison](../../CombUnipotent/AC/HomModel.lean) transfers two arbitrary words that act equally on the all-creation polynomials to every signed realization of the same commutation relations. See AHH1. The central identity is in AHH2. |
| [#664](https://github.com/jiajunma/unipotentrepn/issues/664) | Proved for the algebraic quotient | [The central identity and parameter](../../CombUnipotent/AC/HomIdentity.lean) hold for all ranks with $N\ge n$, including singular weights. [The kernel containment](../../CombUnipotent/AC/HomTransfer.lean) and [application to a nonempty painting](../../CombUnipotent/AC/HomPainting.lean) use the doubled list conventions. See AHH2. AHK1 proves the compact commutation hypothesis for the signed rectangle. The result allows a zero lift. |
| [#673](https://github.com/jiajunma/unipotentrepn/issues/673) | Proved on the signed polynomial space | The [mixed substitution](../../CombUnipotent/AC/HomOperatorsCompact.lean) and [both commutations](../../CombUnipotent/AC/HomCommutation.lean) apply to [the compact group on either sheet](../../CombUnipotent/AC/HomCompactMatrix.lean). [Both central actions](../../CombUnipotent/AC/HomCompactPainting.lean) follow from the smaller character for each scalar twist and a nonempty painting. See AHK1. |
| [#677](https://github.com/jiajunma/unipotentrepn/issues/677) | Partial | AHK1 proves the [sheet parities](../../CombUnipotent/AC/HomParity.lean), [mixed determinant factorization](../../CombUnipotent/AC/HomDetSlices.lean), [block cover](../../CombUnipotent/AC/HomBlockCover.lean) and [ratio identities](../../CombUnipotent/AC/HomRatio.lean). AHK2 fixes the [two candidate characters and the creation matrix](../../CombUnipotent/AC/HomVacuum.lean). Their determinant and weight comparison and the prescribed twist on the quotients remain. |
| [#680](https://github.com/jiajunma/unipotentrepn/issues/680) | Proved on the mixed polarization | AHK2 verifies the [trace convention](../../CombUnipotent/AC/HomTraceUnit.lean), [principal symbol of the target](../../CombUnipotent/AC/HomTargetTop.lean) and [negative source symbol](../../CombUnipotent/AC/HomSourceTop.lean) on all homogeneous polynomials. The two degree bounds apply to all linear tests. [#687](https://github.com/jiajunma/unipotentrepn/issues/687) tracks the diagonal quotient and the induced positive input action. |
| [#681](https://github.com/jiajunma/unipotentrepn/issues/681) | Proved on the signed null fibre | AHK2 constructs the [graded projector and unitary matrix](../../CombUnipotent/AC/HomNullRotation.lean), [compact lift](../../CombUnipotent/AC/HomCompactRotation.lean) and [untwisted polynomial rotation](../../CombUnipotent/AC/HomPolynomialRotation.lean) for each positive degree, including zero dimensions. The compact averaging and finite generation application in (17) remains in [#688](https://github.com/jiajunma/unipotentrepn/issues/688). |
| [#417](https://github.com/jiajunma/unipotentrepn/issues/417) and [#418](https://github.com/jiajunma/unipotentrepn/issues/418) | Natural-language proof | [X1–X7](ac/weyl-orbits.md) classify strong simples on the two arrow spaces by their support orbits, and prove the conormal exchange including simultaneous open conditions. [#419](https://github.com/jiajunma/unipotentrepn/issues/419) tracks the separate algebra reduction. |
| [#419](https://github.com/jiajunma/unipotentrepn/issues/419) and [#408](https://github.com/jiajunma/unipotentrepn/issues/408) | Natural-language proof | [AQ1–AQ7](ac/quiver.md) prove the filtered algebra reduction, the upper bound on pair modules and algebraic exhaustion for good unitary parameters and the one-parity complex linear group. Smooth identification and real wavefront statements are separate. |
| [#409](https://github.com/jiajunma/unipotentrepn/issues/409) | Natural-language proof | [AP1–AP5](ac/unitary-integral.md) prove the unitary absolute estimates and positive integral on both sheets, including a proof of matrix coefficient positivity. The nonzero assertion is separate. |
| [#431](https://github.com/jiajunma/unipotentrepn/issues/431), [#432](https://github.com/jiajunma/unipotentrepn/issues/432) and [#410](https://github.com/jiajunma/unipotentrepn/issues/410) | Natural-language proof | [AD1–AD8](ac/unitary-double.md) identify the sum of the two-step radical pairings with normalized induction and prove nonvanishing and the one-line AC for every corrected smooth history. |
| [#435](https://github.com/jiajunma/unipotentrepn/issues/435) and [#411](https://github.com/jiajunma/unipotentrepn/issues/411) | Natural-language proof | [AS1–AS7](ac/smooth.md) prove the comparison for existing smooth realizations, then use the direct smooth construction and pair upper bound to prove the unitary classification and AC bijection in A08. This does not change any conditional Lean entries. |
| [#19](https://github.com/jiajunma/unipotentrepn/issues/19), [#315](https://github.com/jiajunma/unipotentrepn/issues/315) and [#316](https://github.com/jiajunma/unipotentrepn/issues/316) | Natural-language application | [HC1–HC5](ac/identification.md) use the actual maps and both positivity inequalities. They give 10.9, 5.1 and injectivity in 5.2. The general upper bound (HC5) for arbitrary good packet members is separate. |
| [#444](https://github.com/jiajunma/unipotentrepn/issues/444) | Natural-language strengthening | [OC1–OC5](ac/isometry-chain.md) identify the top PBW ideal with the reduced ideal for every good parameter. Global reducedness is unnecessary. |
| [#445](https://github.com/jiajunma/unipotentrepn/issues/445) | Natural-language proof | [OF1–OF4](ac/half-trace.md) give reduced layers and the admissible expansion for arbitrary pair modules killed by the good ideal. Repetition is still allowed here. |
| [#446](https://github.com/jiajunma/unipotentrepn/issues/446) | Natural-language proof | [OR1–OR4](ac/rigidity.md) lift the kernel of a single homogeneous line quotient in the stated codimension range, then lift the diagonal for two simples. |
| [#447](https://github.com/jiajunma/unipotentrepn/issues/447) | Natural-language proof | [OS1–OS4](ac/divisors.md) prove 3.16 and 5.2–5.3 in both good quaternionic families, and for ordinary quasi-distinguished inputs passing the signed test. This does not cover ordinary boundary divisors in general. |
| [#457](https://github.com/jiajunma/unipotentrepn/issues/457) | Natural-language proof | [OQ1–OQ4](ac/coupled.md) give an injective passage to the coupled module for all ordinary good deletions. The comparison retains the full centre, the disconnected groups and the reflection in excess one. |
| [#472](https://github.com/jiajunma/unipotentrepn/issues/472), [#473](https://github.com/jiajunma/unipotentrepn/issues/473), [#474](https://github.com/jiajunma/unipotentrepn/issues/474) | Proof tasks | The isotropic-frame and formal series steps of [#462](https://github.com/jiajunma/unipotentrepn/issues/462) and [#463](https://github.com/jiajunma/unipotentrepn/issues/463). These separate the missing-sign argument from the multiplicity estimate. |
| [#458](https://github.com/jiajunma/unipotentrepn/issues/458) | Natural-language proof | [DL1–DL5](ac/differential.md) compute the fibre and the length on the stated matrix charts. The smooth Gram calculation includes homogeneous denominators. |
| [#459](https://github.com/jiajunma/unipotentrepn/issues/459), [#461](https://github.com/jiajunma/unipotentrepn/issues/461) | Natural-language proof | [MR1–MR4](ac/mixed-rank.md) and [SC1–SC3](ac/symplectic-source.md) give the type C and M descent of the coefficient at each contributing orbit, with a possible residual reflection. |
| [#473](https://github.com/jiajunma/unipotentrepn/issues/473) | Natural-language proof | [GH1–GH4](ac/gram-heat.md) prove the symmetric differential rank estimate after clearing a fixed power of the determinant. GH1 tests the necessity of this factor on the dual numbers. |
| [#472](https://github.com/jiajunma/unipotentrepn/issues/472) | Natural-language proof | [GW1–GW6](ac/witt-frames.md) descend the actual simple through the two Gram maps and give a simple extension with generators from finite symplectic spans. The determinant choice at the dense coordinate rank is kept. |
| [#462](https://github.com/jiajunma/unipotentrepn/issues/462), [#463](https://github.com/jiajunma/unipotentrepn/issues/463) | Natural-language proof | [GC1–GC5](ac/transverse.md) give the smaller pair, equality of individual lengths and recovery with both recorded bits. The disappearance of an unnecessary bit is separate. |
| [#474](https://github.com/jiajunma/unipotentrepn/issues/474), [#463](https://github.com/jiajunma/unipotentrepn/issues/463) | Natural-language proof | [GZ1–GZ5](ac/missing-sign.md) use the rank cut on the entire smaller symbol, including lower components, and return to actual Gram support. Thus a zero one-chain sign costs no determinant choice at a quasi-distinguished parameter. |
| [#464](https://github.com/jiajunma/unipotentrepn/issues/464), [#19](https://github.com/jiajunma/unipotentrepn/issues/19) | Natural-language proof | [OD1–OD4](ac/ordinary.md) prove JAMS 5.3 for all good parameters together with OS3 and HC4. The bound for a fixed orbit gives exhaustion for quasi-distinguished parameters without the general count in Counting. No kernel status changes. |
| [#494](https://github.com/jiajunma/unipotentrepn/issues/494), [#495](https://github.com/jiajunma/unipotentrepn/issues/495) | Natural-language proof | [GP1–GP5](ac/rectangular.md) identify the two smaller orthogonal modules at complementary ranks. [#496](https://github.com/jiajunma/unipotentrepn/issues/496), [#497](https://github.com/jiajunma/unipotentrepn/issues/497) and [#498](https://github.com/jiajunma/unipotentrepn/issues/498) track the remaining rank and counting steps. |
| [#496](https://github.com/jiajunma/unipotentrepn/issues/496) | Natural-language proof | [GR1–GR5](ac/rotation.md) use a preceding oscillator presentation and the actual determinant components to bound the graph Fourier rank in the balanced step. |
| [#497](https://github.com/jiajunma/unipotentrepn/issues/497) | Natural-language proof | [GD1–GD3](ac/uniform.md) give an injection by a single smaller symplectic class and its dense bits, uniform rank control, and the reflection test on the symplectic side. |
| [#498](https://github.com/jiajunma/unipotentrepn/issues/498), [#19](https://github.com/jiajunma/unipotentrepn/issues/19) | Natural-language proof | [PC1–PC6](ac/exhaustion.md) prove the full good-parity upper bound in 3.6 by the two descents, including the balanced image conditions and final determinant convention. Together with HC1–HC3, OS3 and HC4 this gives 2.4, 3.16 and 5.2 without the general Counting bound. Kernel statuses are unchanged. |
| [#508](https://github.com/jiajunma/unipotentrepn/issues/508), [#509](https://github.com/jiajunma/unipotentrepn/issues/509) and [#511](https://github.com/jiajunma/unipotentrepn/issues/511) | Natural-language proof | [LA1–LA7](ac/levi.md) extend the normalized induction comparison to infinite-dimensional linear factors, using joint top classes and the trace-dual inclusion. The proof includes the determinant-one branch test. [Q1–Q5](parabolic/joint.md) pass from actual linear inductions to integral symbols modulo the strict boundary and compute the individual special classes in the full local algebra. Formal verification of the joint specialization and its inputs remains open. |
| [#521](https://github.com/jiajunma/unipotentrepn/issues/521) | Source comparison | [Library comparisons](ac/library.md) trace the project, Mathlib, classical dominance, Tau Ceti and Langlands-lib results and their hypotheses. The [guide](ac/guide.md) and [index](ac/nodes.tsv) give the argument dependencies by theorem. The [index reader](../../../tools/ac_index.py) checks links, paper and issue keys, coverage of the numbered sections and the order of the dependencies. The checks apply to the prose in the checkout. This is a mathematical reference for subsequent work. It records no new kernel replay. |
| [#534](https://github.com/jiajunma/unipotentrepn/issues/534) | Natural-language proof | [SR1–SR5](ac/single-reduction.md) prove the BV support and localized PBW ideal at all good parameters and the strict quotient used by [#457](https://github.com/jiajunma/unipotentrepn/issues/457). [I176–177](ac/coordinate-derivations.md) prove the local symbol comparison over arbitrary smaller nilpotent layers and recover reducedness above the top under the second induction assertion. [GQ1–GQ4](parabolic/reduction.md) give the SHEAF induction GoodStablePBW, with a finite matrix proof of invariant generation. The formal comparison in AC38 is reusable. The application to this Weyl algebra, the center and the dimension bound remain to be verified in Lean. |
| [#537](https://github.com/jiajunma/unipotentrepn/issues/537), [#538](https://github.com/jiajunma/unipotentrepn/issues/538) and [#545](https://github.com/jiajunma/unipotentrepn/issues/545) | Natural-language proof | [PS1–PS3](ac/projective-sections.md) and [PJ1–PJ6](ac/parabolic-core.md) prove the core formula for the smooth normalized induction. The upper bound in 9.5 uses only evaluation and the closed bound on the incidence. The equality after full saturation also uses jets. Real signed lengths have a separate proof. No new kernel evidence. |
| [#539](https://github.com/jiajunma/unipotentrepn/issues/539) and [#542](https://github.com/jiajunma/unipotentrepn/issues/542) | Natural-language proof | [PB1–PB3](ac/mixed-pbw.md) prove both the full mixed BV and the general linear transpose identities with the local PBW ideals over the top. [P8–P12](parabolic/ideals.md) recover the flag regularly on top and connect the exact ideal and the selected orientation to 2.17 and 2.19 in SHEAF. The proof uses the diagram and dimension results, the new filtrations and the good case of [#534](https://github.com/jiajunma/unipotentrepn/issues/534). The applications of the filtration and lower estimates remain formal proof tasks. |
| [#543](https://github.com/jiajunma/unipotentrepn/issues/543) and [#600](https://github.com/jiajunma/unipotentrepn/issues/600) | Verified A-8.5 and A-8.17 | [IT1–IT4](ac/ideal-transfer.md) prove the target bound from the full moment inclusion by the transferred ideal. [ATV](../../CombUnipotent/AC/NativeBounds.lean) applies it to the actual pair, retaining the geometric map, and to the [smooth](../../CombUnipotent/AC/NativeSmooth.lean) and [integral](../../CombUnipotent/AC/IntegralCycles.lean) projections. The converse of A-8.2 for general modules and the lower bound in A-10.2 remain open. |
| [#551](https://github.com/jiajunma/unipotentrepn/issues/551) and [#562](https://github.com/jiajunma/unipotentrepn/issues/562) | Natural-language proofs | [RT1–RT4](ac/open-parameters.md) extend the half trace to the two parabolic PBW computations and identify the primitive actions. [UJ1–UJ4](ac/unitary-parity.md) prove the unitary pairing obstruction of Counting 7.6 and the converse for existence of the line at a signed point. GCUJ1 verifies the finite counts of #676. The comparison with the matrix stabilizer is #684. Integration, detection and packet sufficiency remain separate. |
| [#564](https://github.com/jiajunma/unipotentrepn/issues/564), [#565](https://github.com/jiajunma/unipotentrepn/issues/565) and [#567](https://github.com/jiajunma/unipotentrepn/issues/567) | Natural-language proof | [UR1–UR6](ac/ordered-chain.md), [UD1–UD5](ac/adjacent-unitary.md) and [UE1–UE4](ac/bad-unitary.md) give an independent upper bound on pair classes by good diagrams in reduced signature. Includes both Fourier rank tests, the adjacent signed inequalities and the paired tail. |
| [#571](https://github.com/jiajunma/unipotentrepn/issues/571) and [#568](https://github.com/jiajunma/unipotentrepn/issues/568) | Natural-language proof | [LR1–LR3](ac/linear-rigidity.md) identify the complex and quaternionic flags. [UB1–UB4](ac/unitary-reduction.md) prove the smooth mixed unitary reduction, its complete AC and unitarity from the upper bound and the actual lower histories. The distributional statement of Counting 7.5 is separate. No new Lean replay. |
| [#335](https://github.com/jiajunma/unipotentrepn/issues/335), [#579](https://github.com/jiajunma/unipotentrepn/issues/579) and [#580](https://github.com/jiajunma/unipotentrepn/issues/580) | Natural-language proof | [CF1–CF5](ac/compact-generation.md) use the existing uniform nilpotent ideal power to recover the semisimple coordinate identically in the effective coefficient ring. CF3 proves the abstract finite generation and CF4 the additional actual fibre statement. Index changes concern proof dependencies only. HW95–97 prove coefficient replacement for [#579](https://github.com/jiajunma/unipotentrepn/issues/579). HW98–109 handle the regular covariant symbols at one and on the punctured line for [#580](https://github.com/jiajunma/unipotentrepn/issues/580). [operator_finite](../../CombUnipotent/LeviExtension/EffectiveOperator.lean) gives the implication from the section map and derivative checks. |
| [#586](https://github.com/jiajunma/unipotentrepn/issues/586) | Natural-language proof | [AM1–AM4](ac/type-a-minors.md) deduce the transpose support and exact top ideal from minors over the doubled filtration, and prove detection and simple annihilation from the symbol bound. This includes the joint quotient and changes of parity. The unrestricted annihilator comparison remains separate. No additional kernel evidence. |
| [#601](https://github.com/jiajunma/unipotentrepn/issues/601), [#602](https://github.com/jiajunma/unipotentrepn/issues/602) and [#603](https://github.com/jiajunma/unipotentrepn/issues/603) | Natural-language proofs | [HF1–HF6](ac/frame-filtration.md) prove finite generation by prime layers and pivot coordinates on all frames including thickened Levi symbols. The generic-length comparison uses reducedness of the total algebra on the open and a count of distinct evaluations. This gives the 9.5 upper bound and the mixed ideal proof without projective sections. No kernel replay is claimed. |
| [#610](https://github.com/jiajunma/unipotentrepn/issues/610) | Natural-language proof | [FT1–FT4](ac/fine-types.md) recover the signed heights from the exact exterior test on the real GL inductions and the fine factors in C07. The scalar identities extend to singular parameters by polynomial dependence. Injectivity here is separate from the upper count. No new kernel evidence. |
| [#611](https://github.com/jiajunma/unipotentrepn/issues/611) and [#613](https://github.com/jiajunma/unipotentrepn/issues/613) | Natural-language proofs | [RG1–RG4](ac/symmetric-derivative.md) and [RC1–RC5](ac/derivative-columns.md) give the Schur derivative, Gram frame and two rank inequalities for one arrow with an ordered target. The application to a full real flag and the count have separate steps. No new kernel evidence. |
| [#612](https://github.com/jiajunma/unipotentrepn/issues/612) · [#613](https://github.com/jiajunma/unipotentrepn/issues/613) · [#614](https://github.com/jiajunma/unipotentrepn/issues/614) · [#615](https://github.com/jiajunma/unipotentrepn/issues/615) | Natural-language proof | [RO1–RO6](ac/real-flags.md) give the two open tests, flag table, determinant bits and adjacent bounds for real GL. [RW1–RW4](ac/marked-walks.md) bound the tables by labelled walks. [RL1–RL3](ac/real-linear.md) complete the pair and smooth classification in Counting 2.12 and the linear cover twist of 2.20. The coherent continuation multiplicity of 7.4 is separate. No new kernel evidence. |
| [#627](https://github.com/jiajunma/unipotentrepn/issues/627) | Natural-language proof | [FL1–FL5](ac/flag-lift.md) lift a pair simple for the mixed quotient to a simple equivariant coefficient module on the flag and prove recovery by sections. The order comparison holds over the top with one reduced flag, including at singular parameters. The classification of the possible flag modules is separate. No new kernel verification. |
| [#628](https://github.com/jiajunma/unipotentrepn/issues/628) · [#641](https://github.com/jiajunma/unipotentrepn/issues/641) · [#642](https://github.com/jiajunma/unipotentrepn/issues/642) | Natural-language proof | [FO1–FO5](ac/flag-orbits.md) classify dense flag data and exclude the excess radical. [FC1–FC3](ac/flag-center.md) match the centers and maximal plane components. [FS1–FS3](ac/one-bad-pair.md) prove the full mixed reduction for one bad pair, including nonrelevance, covers, smooth input and the individual cycle terms. Several bad pairs can have paired slots in the common subspace. No new kernel evidence. |
| [#649](https://github.com/jiajunma/unipotentrepn/issues/649) · [#650](https://github.com/jiajunma/unipotentrepn/issues/650) | Natural-language proof | [PH1–PH3](ac/triangular-detection.md) prove the half-dimension and top detection estimates with a triangular factor. [FR1–FR4](ac/flag-refinement.md) identify the operator images and compare position supports and relative sections. These are steps in the upper bound for several bad pairs. No new kernel verification. |
| [#651](https://github.com/jiajunma/unipotentrepn/issues/651) · [#652](https://github.com/jiajunma/unipotentrepn/issues/652) | Natural-language proof | [FW1–FW3](ac/largest-string.md) recover the largest remaining bad string and the necessary coefficient bimodule. [FK1–FK4](ac/plane-kernel.md) construct an equivariant extension on the isotropic Grassmannian with no symbols over the mixed top. The transfer to compact orbit positions is separate. No new kernel verification. |
| [#347](https://github.com/jiajunma/unipotentrepn/issues/347) | Natural-language refinement | [R1–R5](ac/stabilizer.md) compute the full stabilizer class using the joint source and the finite action on the flags. Taking dimensions recovers D5. This is an additional result beyond the weak identity in the paper. Formalization is open. |
| [#338](https://github.com/jiajunma/unipotentrepn/issues/338) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17) | Natural-language proof of 9.5 | [D1–D5](ac/signed.md) compute the stable branches, the residual signs and the local lengths. Both factors of two and the corrected negative odd split are included. R200 proves the [Cartan permutation criterion](../../CombUnipotent/Orbit/Eigenflag/SplitSign.lean) on a symmetric gap from primitive bottom signs. R201 reads the [fixed choices on every term](../../CombUnipotent/Orbit/Eigenflag/SignedTerms.lean) from (9.8) and identifies their count with the combinatorial coefficient (#359). R206 constructs the [regular negative frame](../../CombUnipotent/Orbit/Eigenflag/NegativeFrame.lean) for an arbitrary skew parameter direction. R207 identifies the [opposite limit](../../CombUnipotent/Orbit/Eigenflag/OppositeLimit.lean) and the [stable count](../../CombUnipotent/Orbit/Eigenflag/StableCount.lean) using the actual transformed pencil (#380). R245 proves [invariance of the full incidence image](../../CombUnipotent/Orbit/Eigenflag/CartanImage.lean) with the original scalar fixed (#616). R246 constructs the [completed action](../../CombUnipotent/Orbit/Eigenflag/CompletedCartan.lean) and its action on minimal primes (#619). R247 attaches [each actual pencil](../../CombUnipotent/Orbit/Eigenflag/PencilBranch.lean) and its transform to a unique component (#620). R248 proves the [orbit tangent test](../../CombUnipotent/Orbit/Eigenflag/SameBranchTangent.lean) for pencils on one completed branch (#639). R249 [separates the two exceptional pencils](../../CombUnipotent/Orbit/Eigenflag/DistinctPencilBranches.lean) by the gap pairing (#643). R250 constructs the [canonical labelling](../../CombUnipotent/Orbit/Eigenflag/PencilLabelling.lean) and identifies the opposite label (#647). ACPI1–6 identify the [permutation](../../CombUnipotent/Orbit/Eigenflag/CartanPrimeLabel.lean), [punctured symmetric product](../../CombUnipotent/Orbit/Eigenflag/SymmetricBranches.lean) and [saturated geometric lengths](../../CombUnipotent/Orbit/Eigenflag/SignedGeometricLength.lean). ACPI7 proves the [module length formula](../../CombUnipotent/Orbit/Eigenflag/WeightedGraphLength.lean) for a bounded inclusion into free branch modules. ACPI11–12 [lift the central basis](../../CombUnipotent/Orbit/Eigenflag/ScalarBasis.lean) and [sum the ranks of the free layers](../../CombUnipotent/Orbit/Eigenflag/OrbitPowerBasis.lean). ACPI13, ACPI15 and ACPI17 prove the [transverse product](../../CombUnipotent/Orbit/Eigenflag/SymmetricGraphSlice.lean), [graph quotient ranks](../../CombUnipotent/Orbit/Eigenflag/GraphSliceRank.lean) and [central layer formula](../../CombUnipotent/Orbit/Eigenflag/TransverseLayerRank.lean) for regular scalar action and free layers. ACPI19 identifies the [quotient and tensor fibre](../../CombUnipotent/Orbit/Eigenflag/GraphTensorEquiv.lean) using the same product evaluation. ACPI20 proves the [comparison through scalar extension and localization](../../CombUnipotent/Orbit/Eigenflag/CompletedPuncturedFibre.lean) at a character with nonzero parameter. ACPI21 sums the [punctured ranks](../../CombUnipotent/Orbit/Eigenflag/SignedAffineLength.lean) under the scalar regularity and orbit layer hypotheses. ACPI22 proves the [identity kernel](../../CombUnipotent/LeviExtension/CovariantKernel.lean) for any intermediate subgroup between the compact and complex Levi and injective right operators. ACPI23 proves [regular detection](../../CombUnipotent/LeviExtension/LeviRegularDense.lean), [surjectivity](../../CombUnipotent/LeviExtension/CovariantSurjective.lean), the [quotient isomorphism](../../CombUnipotent/LeviExtension/CovariantFibreEquiv.lean) and the [stabilizer action](../../CombUnipotent/LeviExtension/CovariantStabilizer.lean). ACPI24–28 compute the kernel and [quotient at every character of the compact cover](../../CombUnipotent/LeviExtension/GeometricEvaluationQuotient.lean). At 63ad5719d and eff408cf3 the transitive type and value check found no paths to the local class, its projections or the SV and top wavefront declarations from the 50 entries. Both `proposition_9_5` and `doubled` still reach `familySchmidVilonen` and `topWavefront`. ACPI29–33 prove the [grading relations](../../CombUnipotent/LeviExtension/WittRelationRange.lean) and general quotient comparison. The transitive type and value probes at 0a75eb096, 15a478926 and a6c23ed4b found no paths from these 41 declarations to the local class, its projections, SV or top wavefront. ACPI34–38 apply these relations at unit and invertible parameters and construct the target action for stable spaces of functions. The same probes at f548b6b40 and 074e4cf98 found no such paths for these 35 declarations. At 1d721300d, ACPI39–42 add the Laurent calculation and the evaluation criterion for covariants. Job 4909685 checked the root build, signature and dependency probes, the Lean audit and downstream test. All 13,788 modules were reachable. None of these 28 declarations reached the registrations. At d54a107ca the eight batches from ACPI43 through ACPI6269 below add the unit quotient and Laurent section calculations. Job 4910123 built the root library, checked the signatures, axioms and direct and transitive dependencies, and ran the Lean audit and downstream test. Strict coverage reached all 13,862 modules. None of the 74 new declarations reached the registrations. At d9c6e78af the 28 further declarations in ACPI71 and ACPI7275 passed fresh replay. XMU 4910760 built the root library, checked the signatures and axioms, and ran the audit and downstream test. After a request for a missing theorem probe on a definitions-only batch, the same worker resumed with the remaining probes. The dependency checks (4910858) cover all 28 declarations transitively and the 23 theorems by direct field paths. None reached the registrations. All 13,902 modules were reachable. Both public applications still reach the registrations.

At ee84788a9, the split-point comparison in [CFM4](ac/compact-fibres.md#cfm4-changing-the-field-and-evaluating-the-total-matrix) passes under its stated hypotheses. The four new batches from ACPI7678 to ACPI8384 cover 46 declarations, including 45 theorems. XMU 4910760 checked the root builds, signatures, axioms and downstream tests through the split comparison. A separate typed application of the reviewed statement checked the representative and single formulas. Direct theorem probes and transitive probes for all 46 declarations (4911106, 4911236 and 4911389) found no paths to the tracked fields. The two original applications still reached the Schmid–Vilonen and top wavefront registrations. The audit covered 13,948 reachable modules. The full reader at this milestone checked 62,343 linked declarations, 6,979 tags and 6,283 statements. All 677 chapter files occurred exactly once. Author and input checks (4911441) matched the 45 accepted Kimi proof drafts, allowing only the recorded preamble adjustments. The conclusion here is an isomorphism of the full split fibres. At e173e1424, the translated case is also proved. All 38 declarations passed fresh replay with only the standard axioms. Slurm 4911487 checked and built the modules. Job 4911517 checked the root, the audit, the representative formula against its independent specification and the replay records. The audit reached 13,986 modules. Probes 4911649, 4911670 and 4911861 found no tracked paths in the 38 declarations. Both public applications still reach the Schmid–Vilonen and top wavefront registrations. Job 4911866 checked attribution and inputs for the 35 Kimi proofs. At 6f48cfa70, the [relative tensor comparison](ac/compact-fibres.md#cfm4-changing-the-field-and-evaluating-the-total-matrix) and punctured support converse are proved for the Laurent module under the stated compact and middle hypotheses. All 88 declarations passed fresh kernel replay with only the standard axioms in 4911954, 4912138, 4912278 and 4912463. Jobs 4911487, 4911934 and 4912404 checked and built the modules. Job 4911950 checked the library root, the audit, the two independent representative and support specifications, and the replay records. The final audit reached 14,074 modules. Probes 4912041, 4912153, 4912301, 4912352, 4912372 and 4912494 found no tracked paths in this batch. Both public applications still reach the Schmid–Vilonen and top wavefront registrations. Jobs 4911949, 4912130, 4912276, 4912335, 4912358 and 4912462 verified the inputs and attribution for the 86 Kimi proofs. At `0b913e10f`, the [fibre dimensions at given translated representatives](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) are proved. Jobs 4912404 and 4911950 checked the modules, library root and audit (14,117 modules). The independent signature and axiom probe for the punctured rank passed after removing two obsolete arguments from the probe. All 43 declarations passed fresh replay with only the standard axioms in 4912753. Job 4912857 checked the replay records. Jobs 4912745, 4912783 and 4912817 verified Kimi provenance. Jobs 4912766, 4912803 and 4912833 found no tracked paths in these declarations. Both public applications still use the Schmid–Vilonen and top wavefront registrations. At `65822dc77`, [CFM5](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) includes the localization and graph rank comparisons and their scope. All 51 declarations passed fresh replay with only the standard axioms in 4913008 and 4913181. The SHEAF checks and builds ran in 4912824. Job 4912857 checked the root, the independent Laurent graph rank signature and axiom probe, audit and replay records. The final audit was repeated on the checked sources after isolating four temporary chart files left by an independent signature probe. It reached 14,168 modules. Jobs 4913024, 4913195, 4913237, 4913306 and 4913411 found no tracked paths in these declarations. Both public applications still reach the legacy registrations. Jobs 4913020, 4913187, 4913226, 4913293 and 4913335 verified Kimi provenance after acceptance. The first provenance check for ACPI115116 preceded acceptance and was repeated. The [ambient chart comparison](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) now continues through `9c85af58e`. Jobs 4913587, 4913716 and 4913787 returned 65 fresh declarations with only the standard axioms. SHEAF job 4913336 checked and built the accepted versions. The first ACPI123 plan ran before the independent chart files were ready and was repeated in 4913526. Job 4913545 checked the root builds, audit, individual signatures and axioms, independent ambient chart rank specification and replay records. The ACPI128131 record command was repeated after the result file was available. Final strict coverage reached 14,233 modules. Jobs 4913688, 4913733 and 4913796 found no tracked paths in these declarations. Both application statements still reach the legacy fields. Jobs 4913594, 4913725 and 4913792 checked Kimi provenance. The [Laurent graph and layer calculations](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) now continue through `36ad9fe9e`. Jobs 4913967 and 4914125 returned 38 fresh declarations with only the standard axioms. SHEAF job 4913957 checked and built the accepted sources, including the separate checks of the rank and sum used for exact input matching. Job 4913930 ran the two downstream library builds, declaration and axiom checks, pending batches, replay records and independent applications of the graph, rank, sum and length theorems. The length probe needed the explicit localization algebra and lattice module to fix implicit parameters. The theorem itself did not change. Final strict coverage reached 14,271 modules. Jobs 4914062 and 4914143 found no tracked paths in the new proofs, while both application statements still reach the original fields. Jobs 4913969, 4914086 and 4914134 checked Kimi provenance. The [path and completion arguments](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) continue through `dfd680b7f`. Jobs 4914468 and 4914793 returned 58 fresh declarations with only the standard axioms. SHEAF jobs 4913957, 4914406 and 4914679 checked the sources. The initial 4914679 staging omitted three uncommitted chart imports. The complete input was rebuilt as a643. Job 4914340 built the root, checked the application of the path length formula and recorded the replays. The scans in 4914676 and 4914811 found no tracked dependency in the new proofs and ten paths in each of the two legacy applications. Strict module coverage reached 14,329. Jobs 4914467 and 4914798 checked the Kimi receipts. The [signed section and translated central calculation](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) continue through `be481aa4e`. SHEAF job 4914679 checked the accepted modules. The original regularity goal had inferred the untranslated quotient action. The corrected declaration specifies the action induced by translation also on the tensor product used for regularity and nilpotence. Jobs 4914996 and 4914997 checked the SHEAF records and Kimi provenance. Job 4914340 checked the root build, independent applications and axiom lists for the path lift, signed section and central length, pending sets and replay record. Job 4914990 returned 37 fresh replays with only the standard axioms. Job 4915024 found no tracked dependencies in these declarations and ten paths apiece for the two legacy applications. Strict module coverage reached 14,366. The [geometric pencil calculation](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) continues at `92086ca07` and `ddffc7c06`. SHEAF jobs 4914679 and 4915228 checked the new modules. The second run rebuilt the dependencies and checked the corrected last equality in the geometric test. Job 4915227 checked the pending sets, the two downstream builds, the three independent applications and axiom lists for the path test, its descent and the central sum, and the replay records. Fresh jobs 4915269 and 4915563 returned 38 and 10 declarations with the three standard axioms. Audits 4915542 and 4915605 found no tracked assumption paths for these declarations and ten apiece for Proposition 9.5 and doubled. Strict coverage reached 14,414 modules. The [transverse tensor calculation](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) continues at `64d7566f2`. SHEAF 4915228 checked the tensor, substitution and separation proofs. Job 4915227 checked the ten pending sets, the root, three applications and axiom lists, and the replay record. Fresh job 4915845 returned 42 declarations with the three standard axioms. Audit 4915898 found no tracked assumption paths for these declarations, ten apiece for Proposition 9.5 and doubled, and strict coverage of 14,456 modules. The [compact correction](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) at `ab5d3f8d6` and `2be12e831` constructs a transverse path for a given signed pencil. SHEAF job 4916138 checked the modules. Job 4916136 checked the pending sets, two downstream builds, the four independent applications and axiom lists for the correction, signed section, signed pencil and orbit chart, and the replay records. Fresh jobs 4916198 and 4916559 returned 49 and 31 declarations with only the three standard axioms. Audits 4916539 and 4916588 found zero tracked paths for these targets and ten each for Proposition 9.5 and doubled. Strict coverage reached 14,536 modules. The [simultaneous lifting argument](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) at `4423dc0c2` and `f5eb49d02` extends an existing complex realization through a nonzero-time local point. SHEAF workers 4916138, 4916724 and 4917752 checked these modules. Jobs 4916725 and 4917753 checked the pending sets, downstream builds, independent applications and axiom lists for the geometric fibre, tuple, matrix and time lifts, and replay records. Fresh jobs 4916869 and 4917946 returned 41 and 25 declarations with only the three standard axioms. Audits 4917745 and 4918241 found zero tracked paths for these targets and ten each for Proposition 9.5 and doubled. Strict coverage reached 14,602 modules. [Corrected pencils](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) at `f27294734` carry their own character pair once the initial punctured realization is supplied. Jobs 4917752 and 4918272 checked the modules on the way to ACPI219229 and the [independent projected trace tests](ac/projected-traces.md) at `728225b9c` and `becc80304`. Job 4918372 built the affected downstream roots, checked independent applications and produced the replay rows. Fresh jobs 4918367 and 4918618 returned 20 and 60 declarations with no replay hits and only the standard axioms. Audits 4918576, 4918665 and 4918691 found no tracked paths from these declarations and ten each for Proposition 9.5 and doubled. Strict coverage reached 14,682 modules. [ACPI230243](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) at `5bb201706` separates corrected graphs by the derivative test and proves the transverse sum under the pencil and layer hypotheses. The actual signed pencil construction, identification of both layers and application to normalized induction remain open. [ACPI318319 and ACPI320331](ac/projected-traces.md#filtering-the-tests-by-compact-coefficients) at `edda78057` and `382bf03de` give the algebraic comparison of multiplicities and the compact functional. Jobs 4918272 and 4918764 checked the source batches. Jobs 4918372 and 4918881 checked the plans and downstream uses, with 4918881 checking the three downstream roots and replay rows. Fresh 4918880 and 4919146 inspected 2 and 59 declarations with no replay hits and only the three standard axioms. Audits 4919082, 4919179 and 4919205 found no tracked dependency paths on these declarations. Both public character callers still had ten paths each. Strict import coverage reached 14,743 modules.

[ACPI244250 and ACPI251255](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) checked the short correction used by Theorem 2.1. Source and downstream jobs 4919392 and 4919424 checked the affected files, the root, field paths and ledger inputs. Fresh jobs 4919423 and 4919802 checked 33 and 19 declarations with no replay hits and only standard axioms. Audits 4919752 and 4919848 found no tracked paths on these declarations. The last strict coverage check reached 14,795 modules. Both public character callers still had ten paths each, including the two character comparisons. The compact realization, module lengths and comparison with actual normalized induction are still required.

[ACPI256268 and ACPI269277](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) prove the signed velocity count and the simultaneous graded decomposition of every long row. Jobs 4919392 and 4919424 checked the source batches, downstream builds, both independent applications, signatures and axiom reports. Fresh jobs 4920006 and 4920149 inspected 52 and 25 declarations without replay hits or nonstandard axioms. Audits 4920046 and 4920177 found zero tracked paths on the new declarations. The latter audit covered 14,872 modules. The two public character callers still have ten tracked paths each. No claim of compact conjugacy of the assembled family or equality of the induced cycle is recorded here.

[ACPI278285 and ACPI286293](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) match simultaneous graded frames to a fixed parabolic on the whole punctured line. Source checks ran in 4920162. Downstream job 4920299 checked the two revisions, including the explicit application of `pencil_orbit_formula` and the axiom report. Fresh jobs 4920566 and 4920974 checked 31 and 25 declarations with no replay hits and only standard axioms. Audits 4920848 and 4921014 found zero tracked paths for these targets and ten each for the public proposition and doubling. The last audit covered 14,928 modules. Constructing the simultaneous frames, recognizing their signed middle point and proving the module length comparisons remain separate obligations.

[ACPI294400, ACPI401410 and ACPI411415](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) treat the sum of the graded models and the two orientations on each string. Source checks ran in 4920162 and 4920980. Downstream job 4921116 built the three revisions and checked explicit applications and axiom reports for `pencil_witt_formula` and `pencil_column_formula`. Fresh jobs 4921115 and 4921354 checked 19, 31 and 17 declarations, with zero replay hits and only standard axioms. Audits 4921329, 4921382 and 4921467 found zero tracked paths for these targets and ten each for the public proposition and doubling. The latest audit covered 14,995 modules. The dimension and signed middle comparisons and the module identification are separate obligations.

[ACPI416427 and ACPI428440](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) give the signed primitive dimensions and the velocity separation at the specified nilpotent, under the width and split-plane tests. Source jobs 4920980 and 4921589 and downstream job 4921560 checked the batches, including explicit applications and axiom reports for the residual and signed section results. Fresh jobs 4921710 and 4922029 verified 43 and 34 declarations with zero replay hits and only standard axioms. Audits 4921983 and 4922062 found no tracked paths on these targets, and ten each on the public proposition and doubling. The latter covered 15,072 modules. The signed term, length and module comparisons remain distinct obligations.

[ACPI441451 and ACPI452458](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) identify the middle in both orientations and give the transverse length at a permitted term for the stated localized lattices. Source jobs 4921589 and 4922557 and downstream job 4921560 checked these batches, including explicit applications and axiom reports. Fresh jobs 4922373 and 4922830 verified 30 and 17 declarations with zero replay hits and only standard axioms. Audits 4922407 and 4922872 found no tracked paths for these targets and ten each for the public proposition and doubling. The latter audit covered 15,119 modules. The exhaustive signed alternative and the actual filtered module comparison remain separate.

[ACPI459471 through ACPI485488](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) prove the signed alternative and the conditional local rank formula at all fitted targets. They also sum the source layers and exclude points outside the ambient list. Source job 4922557 and downstream jobs 4921560 and 4923422 checked the new declarations and downstream library. Fresh job 4923226 verified 37, 21, 13 and 12 declarations with zero replay hits and only standard axioms. Audits 4923268, 4923287, 4923369 and 4923708 found no tracked paths for these targets and ten each for the public proposition and doubling. The final audit covered 15,202 modules. The comparisons with the actual filtered module and its target lengths are open.

[ACPI489497 and ACPI498505](ac/compact-fibres.md#cfm5-recovering-a-complex-rank-on-a-formal-path) prove the effective equations on a middle layer and the scalar lemmas on regularity and power clearing. Source job 4923439 and downstream job 4923422 checked both batches. Fresh 4923967 checked 30 and 24 declarations with zero replay hits and only standard axioms. Audits 4924042 and 4924075 found no tracked paths for these targets and ten each for the public proposition and doubling. The final audit covered 15,256 modules. Constructing the common stable lattice, proving its free layer identities and comparing the normalized action remain open. The actual normalized family, residual image on extended sections, signed ranks and application of the [standalone AC formula](ac/induction-proof.md#exact-target) remain. See [the stepwise comparison](ac/induction-proof.md) and [#689](https://github.com/jiajunma/unipotentrepn/issues/689). |
| [#335](https://github.com/jiajunma/unipotentrepn/issues/335) | Partial | [C1–C8](ac/compact.md) derive the compact picture and the scaled symbol, prove finite generation at the chosen parameter by the algebraic criterion of #238, and identify the two axes of #336. [Compact restriction](../../CombUnipotent/LeviExtension/CompactModelFactor.lean), [tensor realization](../../CombUnipotent/LeviExtension/CompactModelRealization.lean) and [reciprocity](../../CombUnipotent/LeviExtension/CompactModelFrobenius.lean) hold for arbitrary coefficients on a smooth section model, with the explicit overlap action and compact direction hypotheses. The [descent rows](../../CombUnipotent/LeviExtension/CompactModelRowAdmissible.lean) and [split blocks](../../CombUnipotent/LeviExtension/CompactModelBlockAdmissible.lean) inherit admissibility from the smaller group by finite sampling. The lattice implication is proved in [#460](https://github.com/jiajunma/unipotentrepn/issues/460), HW63–66. DB59B proves the [image on each type](../../CombUnipotent/LeviExtension/CompactModelImageEquality.lean), [tensor description](../../CombUnipotent/LeviExtension/CompactModelSections.lean) and [actual Rallis intertwiner](../../CombUnipotent/LeviExtension/CompactModelRallis.lean) for the normalized charts. The passage to the algebraic compact cover, the symbol and the application of the lattice criterion to these sections remain. [#487](https://github.com/jiajunma/unipotentrepn/issues/487) derives the two power and chain hypotheses in HW67–69. [#504](https://github.com/jiajunma/unipotentrepn/issues/504) passes from punctured generation to the columns and identifies both axes under the prescribed generation conditions. [#510](https://github.com/jiajunma/unipotentrepn/issues/510) derives both axis hypotheses using one finite homogeneous enlargement. [#524](https://github.com/jiajunma/unipotentrepn/issues/524) connects the enlargement to RS20 under the scaled bracket and compact action hypotheses. [#531](https://github.com/jiajunma/unipotentrepn/issues/531) constructs the local span at (1,z) and derives the auxiliary generation and projected column hypotheses. [#541](https://github.com/jiajunma/unipotentrepn/issues/541) reduces the initial compact lattice to generation at a single semisimple point. [#553](https://github.com/jiajunma/unipotentrepn/issues/553) identifies the invariant algebra of the base for every real endomorphism. [#569](https://github.com/jiajunma/unipotentrepn/issues/569) proves recovery on the real Witt decomposition for every nonzero scalar. ACPI8–10 prove [cycle_of_symbol](../../CombUnipotent/LeviExtension/CycleOfSymbol.lean) for a local evaluation with rational embedding, action and block data and finite unit symbol. ACPI14 and ACPI16 derive the effective finite image, unit kernel and three scaled action laws in [cycle_of_line_actions](../../CombUnipotent/LeviExtension/CycleOfLineActions.lean). ACPI18 applies the [affine grading](../../CombUnipotent/LeviExtension/CycleOfAffineFamily.lean) to this comparison. Identifying the full fibre and the symbol with normalized induction and its section model remains open. |
| [#337](https://github.com/jiajunma/unipotentrepn/issues/337) | Complex top specialization proved | [G1–G7 and proof index](ac/eigenflags.md#verification-status-for-g1g7). The [special image](../../CombUnipotent/Orbit/Eigenflag/SpecialImage.lean) and [maximal power ranks](../../CombUnipotent/Orbit/Eigenflag/CentralMaximum.lean) precede the column cutoff. For the full complex isometry group and every insertion at least the second middle column, [top_specialization](../../CombUnipotent/Orbit/Eigenflag/TopSpecialization.lean) identifies the flags, formal branch count and generic length numerically (R243–R244). The two exceptional cases have length two. The empty column and every other case have length one. The symmetric calculation belongs to [#338](https://github.com/jiajunma/unipotentrepn/issues/338) and the general module support statement to [#284](https://github.com/jiajunma/unipotentrepn/issues/284). |
| [#336](https://github.com/jiajunma/unipotentrepn/issues/336) | Closed | [S1–S6](ac/specialization.md) give the argument. [RS9](../../CombUnipotent/AC/ReesTopComparison.lean) compares support and integral top classes for the two specializations when the unsaturated origin is finite over the slice with nilpotent support. [RS10](../../CombUnipotent/AC/ReesOrbitLayers.lean) retains every ideal layer at each full stabilizer. [RS10B](../../CombUnipotent/AC/ReesHomogeneousComparison.lean) reads a single integral class on both sides. [RS11–RS15](../../CombUnipotent/AC/ReesFamilyComparison.lean) derive the origin conditions from finite compact types over the parameters, degree-one symbols and a generated residue with parameter kernel. [RS16](../../CombUnipotent/AC/ReesFamilyOnTerms.lean) needs only that the kernel kill the two common terms. [RS17](../../CombUnipotent/AC/ReesJointSymbols.lean) derives the residue action in this quotient from operator relations. [RS18](../../CombUnipotent/AC/ReesOriginGrading.lean) descends the grading. [RS19](../../CombUnipotent/AC/ReesPlaneTypes.lean) derives the parameter and compact type conditions from the admissible embedding. [RS21](../../CombUnipotent/AC/ReesEmbeddedComparison.lean) combines the hypotheses of S3. [RS22](../../CombUnipotent/AC/ReesAdmissibleFamily.lean) permits any ambient operator algebra. [RS23–RS24](../../CombUnipotent/AC/ReesLatticeComparison.lean) prove independence and additivity on the punctured axis. [RS25–RS26](../../CombUnipotent/AC/ReesClosedLimit.lean) supply the finite-symbol criterion and the closed limit. [RS28–RS30](../../CombUnipotent/AC/ReesReadKernel.lean) construct the filtration from Laurent coefficients and identify the symbol map and both actions. [RS44](../../CombUnipotent/AC/ReesCycleLimit.lean) supplies the support limit and the classes for every good filtration. [RS45](../../CombUnipotent/AC/ReesWeakAffine.lean) reads the same integral weak cycle on either saturated reduction of the affine family, for both cover conventions. The [continuous comparison](../../CombUnipotent/AC/ReesWeakNative.lean) requires a genuine model and an intertwining injection covering the compact-finite vectors. This closes the algebra comparison. The normalized sections (#335), signed multiplicities (#338) and full central domain (#794) are separate in the [direct argument](ac/induction-proof.md). |
| [#794](https://github.com/jiajunma/unipotentrepn/issues/794) | Partial | [CR1–CR4](ac/central-ranks.md) prove the rank comparison for an embedded graded module and the sum of the readings on a common orbit table. Identifying both central summands on normalized sections, computing the [signed ranks](ac/signed.md#d5-the-complete-formula) and applying recognition in 10.5 remain separate steps. |
| [#17](https://github.com/jiajunma/unipotentrepn/issues/17) | Active | [#241](https://github.com/jiajunma/unipotentrepn/issues/241) is complete. R184–R185 prove the [zero section formula](../../CombUnipotent/LeviExtension/ZeroSection.lean) for the source of JAMS Proposition 9.5. The joint support includes all primes and the multiplicities agree even when the linear factor acts on multiplicity spaces. [#254](https://github.com/jiajunma/unipotentrepn/issues/254) has the target bound and (9.38) in R186 under the [support inclusion](../../CombUnipotent/LeviExtension/InducedBound.lean) and separate registrations for Schmid–Vilonen and the top character identity. R187 proves the conditional identities and derives the actual source fibre and its determinant translate, completing #254. JAMS p. 70 requires dimension at least two throughout Proposition 10.5. [#266](https://github.com/jiajunma/unipotentrepn/issues/266) is complete. R188 proves the transfer and [weak sum](../../CombUnipotent/LeviExtension/ChartSum.lean) from the three inputs on a single realization per character. Separation in C and M for a general source requires the two weak bounds. They follow for marked sources. R189 completes [#276](https://github.com/jiajunma/unipotentrepn/issues/276) and [#283](https://github.com/jiajunma/unipotentrepn/issues/283). The [compact trace calculation](../../CombUnipotent/LeviExtension/ChartFormula.lean) supplies the top equation via the ordinary expansions. Track support, Schmid–Vilonen, separate limits, single-group traces and kernels in #284–#288. R190 proves [#289](https://github.com/jiajunma/unipotentrepn/issues/289) by finite rank traces and the single-group limits with explicit hypotheses. R191 proves [#291](https://github.com/jiajunma/unipotentrepn/issues/291) and reduces this application to a two-shape support bound even for zero leading coefficient. R192 proves the equivalence with the ordinary density and image trace assertions on each action. Prove these in #290, the support bound in #284, and the remaining character inputs in #285 and #286. R193–R194 complete [#307](https://github.com/jiajunma/unipotentrepn/issues/307) for arbitrary multiplicities. On normalized sections with weak readings the scalar lower bound is equivalent to the marked output assertion. The [criterion](../../CombUnipotent/LeviExtension/SectionCriterion.lean) requires the independent numerical estimate. R195 proves [#328](https://github.com/jiajunma/unipotentrepn/issues/328) and derives the bound on the dense rows from the two upper estimates. R196 proves the open comparison across a smaller quotient in [#341](https://github.com/jiajunma/unipotentrepn/issues/341). R197 completes the application to the actual image closure. The [all-row criterion](../../CombUnipotent/LeviExtension/FibreCriterion.lean) uses arbitrary good filtrations on the normalized sections, with no prior target reading. The general character induction theorem in A.3 remains external. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Open | [6.7](../../CombUnipotent/Analysis/NativeRallisFunctions.lean), [7.9(e) and 7.10](../../CombUnipotent/Analysis/NativeRallisAll.lean) hold without a registered input, including dimension zero. [Theorem 7.5](../../CombUnipotent/Analysis/NativeRallisBlockTheorem.lean) and [Lemmas 7.6 and 7.7](../../CombUnipotent/Analysis/NativeRallisCellTheorem.lean) hold on every split system of Section 7.2 for μ > 2|ν|−κ−m, using the prescribed embeddings, the two genuine signs when required and the twist (7.13). [The common Hilbert realization](../../CombUnipotent/Analysis/NativeRallisSourceSmooth.lean) and [7.8 for native classical groups](../../CombUnipotent/Analysis/NativeRallisSourceSurjectivity.lean) are proved. The [full Rallis decomposition](../../CombUnipotent/Analysis/NativeRallisComplete.lean) proves 7.9(a)–(d) for every allowed k ≥ 2 and every specified large cover. In C* the [native compact frequencies](../../CombUnipotent/Analysis/NativeRallisSpectrumNative.lean) and [smooth synthesis](../../CombUnipotent/Analysis/NativeRallisSpectrumRealization.lean) give the closed embedding and the open quotient with the exact kernel, including the lower term of size zero. [Theorem 7.12](../../CombUnipotent/Analysis/NativeRallisAllBlocks.lean) holds in all four cases on the full range k ≥ 2 and κ ≥ 0. [Compact conjugation](../../CombUnipotent/Analysis/NativeRallisFlagSection.lean) supplies the scalar sections on the prescribed blocks. For general reductive groups in 7.8, [the common zeros contract](../../CombUnipotent/Analysis/NativeRallisReductiveMinimum.lean). The [Cartan weight](../../CombUnipotent/Analysis/NativeRallisReductiveVolume.lean) and [finite equations](../../CombUnipotent/Analysis/NativeRallisReductiveEquation.lean) are proved. The [polynomial bound](../../CombUnipotent/Analysis/NativeRallisReductiveBound.lean) gives [a Hilbert realization with bounded Casimir](../../CombUnipotent/Analysis/NativeRallisReductivePlacement.lean). [Compact derivatives recover both topologies](../../CombUnipotent/Analysis/NativeRallisReductiveTopology.lean), proving [Lemma 7.8](../../CombUnipotent/Analysis/NativeRallisReductiveSurjectivity.lean) for the given map in real reductive Cartan coordinates. [One real cycle computation per character](../../CombUnipotent/Analysis/NativeRallisRealCharts.lean) suffices for [10.6](../../CombUnipotent/Analysis/NativeRallisCyclesNative.lean) (#17). Source ranks, measured second classes and full lift bounds for the two determinant tests give the weak equality. [Assigned classes and marked orbit sources](../../CombUnipotent/Analysis/NativeRallisDeckCycles.lean) supply the genuine sign from the valid graded representation. The latter give actual measurements. For mixed signs the [genuine direct summand](../../CombUnipotent/Analysis/NativeRallisDeckSource.lean) retains the pairing and bound. Its [projection agrees with vacuum averaging](../../CombUnipotent/Analysis/NativeRallisDeckTwist.lean). [The two radical quotients](../../CombUnipotent/Analysis/NativeRallisDeckIterated.lean) and [all measured outputs](../../CombUnipotent/Analysis/NativeRallisDeckOutputs.lean) agree under projection. [The projected source](../../CombUnipotent/Analysis/NativeRallisDeckBounded.lean) and [mixed measurements](../../CombUnipotent/Analysis/NativeRallisDeckMeasured.lean) use the real induction comparison only on the genuine summand. In C* the [smaller quotient](../../CombUnipotent/Analysis/NativeRallisBoundaryQuotient.lean) satisfies the strict rank bound. [Exactness](../../CombUnipotent/Analysis/NativeRallisBoundaryThird.lean) gives the whole marked class on the section from the upper images. [The normalized chart](../../CombUnipotent/Analysis/NativeRallisBoundaryStar.lean) has a good filtration and a global ideal power bound for marked sources, leaving the numerical estimate. For any multiplicity the [two actual quotients](../../CombUnipotent/Analysis/NativeRallisQuotientRows.lean) have assigned classes and [their weak sum](../../CombUnipotent/Analysis/NativeRallisQuotientSum.lean) is read on every normalized section, [including mixed signs](../../CombUnipotent/Analysis/NativeRallisQuotientMixed.lean) after projection. [Second ranks](../../CombUnipotent/Homogeneous/DoubleRankSecond.lean) in #356 hold for every complex class in (4.9) and every fixed intermediate signature. [Signed coefficients](../../CombUnipotent/Homogeneous/DoubleRankCoefficients.lean) are verified with all intermediate signatures, including the two parity restrictions and padded columns. [Both first quotients](../../CombUnipotent/Homogeneous/DoubleRankReflection.lean) give the full matching rank in defect one. The [fixed-signature composite](../../CombUnipotent/Homogeneous/DoubleRankDouble.lean) vanishes in the opposite sector. [The complete geometric sum](../../CombUnipotent/Homogeneous/DoubleRankTotal.lean) equals signed induction with the prescribed factor on the full matching sector, including [thickened sources](../../CombUnipotent/Homogeneous/DoubleRankApplied.lean). The [determinant action](../../CombUnipotent/Homogeneous/DoubleRankThick.lean) and [prescribed groups](../../CombUnipotent/Homogeneous/DoubleRankStandard.lean) give the same [sum on every good source filtration](../../CombUnipotent/Homogeneous/DoubleRankActual.lean). The [isotropic flag](../../CombUnipotent/Homogeneous/DoubleRankOnFlag.lean) comparison follows from (9.38) on the chosen full model and [recovers (9.38)](../../CombUnipotent/Homogeneous/DoubleRankNormalized.lean) on the joint zero section. This formula remains open in #17. [Pointwise rank comparison](../../CombUnipotent/Analysis/NativeRallisQuotientProjected.lean) gives [10.6 for a zero source reading](../../CombUnipotent/Analysis/NativeRallisQuotientEmpty.lean) on the original pair, including nonzero modules on smaller orbits. [The section sum](../../CombUnipotent/Homogeneous/DoubleRankSections.lean) and [the geometric sum](../../CombUnipotent/Homogeneous/DoubleRankSectionSum.lean) give 10.6 under (9.38) on the chosen sections, also on [mixed sources](../../CombUnipotent/Homogeneous/DoubleRankMixed.lean). [Equality of the sums](../../CombUnipotent/Homogeneous/DoubleRankCriterion.lean) is equivalent to both output assertions on the marked locus. The lower bound remains open. Neither generation nor #37 is used in 10.6. |
| [#16](https://github.com/jiajunma/unipotentrepn/issues/16) | Partial | [AC1–AC7](AC.md#ac08-which-closure-is-used) cover the weighted quotient, closure criterion, regular moment geometry and two kernel terms. The [attributed port](../../CombUnipotent/ClassicalDominance/README.md) is used in both dominance chains. [AC8](AC.md#ac16-evaluation-and-the-stabilizer-quotient) proves invariant evaluation. [AC9–AC11](AC.md#ac17-from-representations-to-a-geometric-map) construct the full geometric homomorphism. [AC12](AC.md#ac06-top-fibres-and-additivity) proves additivity on the slice, independence and 8.13. [AC13](AC.md#ac18-the-two-possible-losses) proves the commutative and graded comparisons on both sheets. [AC14](AC.md#ac17-from-representations-to-a-geometric-map) transports these statements to complex classes of equivariant orbit bundles. [AC15](AC.md#ac05-the-two-support-conditions) proves strict exactness and cycle additivity on the algebraic modules. [AC16](AC.md#ac06-top-fibres-and-additivity) identifies equivariance and finiteness on the actual coordinate ring with the polynomial presentation. [AC17](AC.md#ac05-the-two-support-conditions) proves the forward implication of 8.2 by evaluation in the enveloping algebra. [AC18](AC.md#ac05-the-two-support-conditions) proves the converse from a single witness per irreducible and removes the comparison input from the source and from exact sequences. [AC19](AC.md#ac05-the-two-support-conditions) reduces the witness to three dimension estimates and proves the intersection formula for component translates. [AC20](AC.md#ac05-the-two-support-conditions) proves the full component formula in #189. [AC21](AC.md#ac05-the-two-support-conditions) proves the growth estimate on every compatible good filtration and leaves the two orbit estimates in #190 and #192. [AC22](AC.md#ac05-the-two-support-conditions) proves the four auxiliary steps for #190. The dense support argument now requires the primitive ideal result #140 on the skew algebra and the strict boundary estimate #192. [AC23](AC.md#ac05-the-two-support-conditions) proves #209 and #210 and reduces #192 to #211 and #212. [AC24](AC.md#ac05-the-two-support-conditions) proves #211–#214 and #192. Only #140 on the classical skew algebra remains for the converse in 8.2. [AC25](AC.md#ac18-the-two-possible-losses) proves the nilpotent transport of #236 and reduces #235 to the central quotient in #249. [AC26](AC.md#ac18-the-two-possible-losses) proves #235 and completes #236, #246–249 for the full classical range. [AC27](AC.md#ac18-the-two-possible-losses) proves #237 for arbitrary finite dimensional compact tests. [AC28](AC.md#ac18-the-two-possible-losses) proves #50 and leaves only the target witness for the annihilator bound in the polynomial model. [AC30](AC.md#ac05-the-two-support-conditions) proves #297 for the direct classical approach to #190. [AC31](AC.md#ac05-the-two-support-conditions) proves the algebraic saturation criterion in #299. [AC29](AC.md#ac02-leading-terms-and-the-full-quotient) proves #262 on the whole polarization. [AC32](AC.md#ac04-why-the-image-filtration-is-good) proves #263 and Lemma 8.3 for every full chart. [AC33](AC.md#ac19-the-range-and-the-quotient-chain) proves #329 for surjective morphisms on the prescribed covers. [AC34](ac/annihilator.md#p3-dimensions-and-the-maximal-stratum) proves #301 on the entire proper boundary. [AC37](AC.md#ac04-why-the-image-filtration-is-good) proves 8.4 on every prescribed signature. [AC38](ac/strictness.md#k3-a-filtered-cokernel-lemma) proves the local strictness criterion. [AC39](../../CombUnipotent/AC/TraceRelations.lean) proves the two relation identities in #346. [AC41](../../CombUnipotent/AC/SmallExcess.lean) proves the differential criterion in #390. [AC42](../../CombUnipotent/AC/NaturalShift.lean) identifies the two symbol conventions in #392. Follow the [21 steps](ac_steps.tsv) for the PBW, length and analytic obligations. |
| #15, #17–#20 | Open | Follow the [individual proof obligations](work.tsv) and the scope column in [entries.tsv](entries.tsv). Existing partial results and external statements remain available. |
| [#27](https://github.com/jiajunma/unipotentrepn/issues/27) | Closed | [Real duality](../../CombUnipotent/Howe/RealDuality.lean), [heads and positive quotients](../../CombUnipotent/Howe/Consequences.lean) and [closure](../../CombUnipotent/Analysis/NativeClosure.lean) hold for all normalized real classical pairs. The [faithful tower](../../CombUnipotent/Howe/SmoothDuality.lean) and [twisted rows](../../CombUnipotent/Howe/SmoothRowHead.lean) are verified in THZ and THAA. [The catalog](../../CombUnipotent/Howe/RealCatalog.lean) uses the chart identification. See HW21 for the exact [history scope](../../CombUnipotent/Howe/History.lean). This does not assert nonvanishing at a specified level or the independent central transfer in #173. |
| [#65](https://github.com/jiajunma/unipotentrepn/issues/65) | Closed | [Closed image and strict projections](../../CombUnipotent/Howe/ClosedImages.lean) for all real classical covers. The proof uses fixed comparison, central equations, polynomial bounds and dyadic smoothing. No rapid generation or general globalization input remains. |
| [#120](https://github.com/jiajunma/unipotentrepn/issues/120) | Closed | [Dyadic absorption](../../CombUnipotent/Howe/DyadicBound.lean) and [uniform induction](../../CombUnipotent/Howe/InducedTopology.lean) apply to [the quotient by the kernel](../../CombUnipotent/Howe/RelationQuotient.lean) with its given quotient topology. The proof uses an iterated error with arbitrary cancellation order. |
| [#173](https://github.com/jiajunma/unipotentrepn/issues/173) | Verified transfer and registry migration | [Row coordinates](../../CombUnipotent/Howe/CenterAtStage.lean) give actual operator transfer on every compatible frame. [Lemma 10.7](../../CombUnipotent/Howe/CenterStageCharacter.lean) includes both twists and the zero output. The registered Przebinda field has been removed. The [history](../../CombUnipotent/Howe/CenterNormalized.lean) and wall specialization retain the choices of oscillator and use Duflo through the stages. The [integral application](../../CombUnipotent/Howe/CenterApplication.lean) still takes the catalog, atlas, wall, cycles and the remaining inputs. See THBJK. |
| [#491](https://github.com/jiajunma/unipotentrepn/issues/491) | Verified on single-group data | [Change of chart](../../CombUnipotent/Howe/CenterChartCatalog.lean) gives the native center at every admissible signature from a normalized Lie model. The [tower character](../../CombUnipotent/Howe/CenterIndexedHistory.lean) also holds on open quotients and iterates. The [projection test](../../CombUnipotent/Howe/CenterIndexedProjection.lean) uses the lower bound of #386 and the indicated cycle test of #368, with the latter discharged in its three stated two-row ranges. See THBJK. |
| [#529](https://github.com/jiajunma/unipotentrepn/issues/529) | Verified | The [highest coefficients](../../CombUnipotent/Howe/SymbolSeparation.lean) separate elements of the entire center of every reductive flag. THBL includes all ranks, central directions, and arbitrary complex weights. |
| [#536](https://github.com/jiajunma/unipotentrepn/issues/536) | Verified | [Signed symmetry](../../CombUnipotent/Howe/SignedSquares.lean) applies to arbitrary complex parameters of the full invariant center, including the outer action for even orthogonal groups. The [two triangular formulas](../../CombUnipotent/Howe/HarishCharacter.lean) fix the matrix convention. THBMS. |
| [#548](https://github.com/jiajunma/unipotentrepn/issues/548) | Verified on the native tower | [Matrix charts](../../CombUnipotent/Howe/HarishNative.lean) supply the full invariant center and its evaluations for each valid signature, with an arbitrary adapted final basis. The character on the full row, open quotients and iterates requires no input catalog. THBMS. |
| [#563](https://github.com/jiajunma/unipotentrepn/issues/563) | Verified | The [original differential](../../CombUnipotent/Howe/HarishLift.lean) has the half-neutral invariant character on every row including zero. The [projection equations](../../CombUnipotent/Howe/HarishEquations.lean) identify exactly the pulled-back kernel. The [projection](../../CombUnipotent/Howe/HarishProjection.lean) retains #386 and the indicated point test of #368. THBMS. |
| [#575](https://github.com/jiajunma/unipotentrepn/issues/575) | Verified reduction | The [dimension comparison](../../CombUnipotent/Howe/CoreIntrinsic.lean) reduces the lower test over all proper ideals to the single greatest stable ideal. The inequality for that ideal remains #386. THBMS. |
| [#583](https://github.com/jiajunma/unipotentrepn/issues/583) | Verified conditional implication | [Lemma 10.8](../../CombUnipotent/Howe/CoreLemma.lean) for the actual simple smooth action assumes the marked support bound, the invariant character and the single lower bound of #386. The [tower application](../../CombUnipotent/Howe/CoreLifts.lean) supplies the invariant character. THBMS. |
| [#606](https://github.com/jiajunma/unipotentrepn/issues/606) | Verified reduction and zero orbit | [Special membership](../../CombUnipotent/Howe/PacketAction.lean) uses the actual quotient action and the remaining dimension bound. The [zero orbit](../../CombUnipotent/Howe/PacketZero.lean) discharges the estimate and gives the nonmetaplectic first rows. THBMS. |
| [#608](https://github.com/jiajunma/unipotentrepn/issues/608) | Verified for every one-row painting | The [even Weyl kernel](../../CombUnipotent/Howe/EvenIdeal.lean) and [top support](../../CombUnipotent/Howe/PacketSupport.lean) give the [one-row theorem](../../CombUnipotent/Howe/PacketFirst.lean) including the metaplectic case. Exhaustion of the packet is separate. THBT. |
| [#658](https://github.com/jiajunma/unipotentrepn/issues/658) | Verified A-10.7 | The [full-path theorem](../../CombUnipotent/Howe/HarishPaper.lean) constructs the standard action on each signed history, proves its scalar identity for every representative and identifies the exact invariant kernel when the output is nonzero. HT107. The [proof](HOWE.md#lemma-107-on-a-whole-smooth-history) distinguishes scalar action from occurrence. |
| [#617](https://github.com/jiajunma/unipotentrepn/issues/617) | Verified on the matrix flags and actual signed rows | The [normalized trace](../../CombUnipotent/Howe/CentralFunctional.lean) detects the full maximal ideal via its pairing radical. The [full isometry core](../../CombUnipotent/Howe/CentralStable.lean) recovers the greatest stable ideal and the [painted action](../../CombUnipotent/Howe/CentralPaint.lean) uses the given half-neutral parameter. THBU. |
| [#633](https://github.com/jiajunma/unipotentrepn/issues/633) | Verified for the dominant integral tests | The [finite alternant](../../CombUnipotent/Howe/WeylFormula.lean) gives the [matrix trace moments](../../CombUnipotent/Howe/WeylTests.lean) on the same finite simple quotient. THBV. Continuation to arbitrary weights is tracked in #644. |
| [#314](https://github.com/jiajunma/unipotentrepn/issues/314) | Proved | [Spectral substitution](../../CombUnipotent/Howe/CenterSpectral.lean) for matching operators from joint triangular coefficients. Both ranks, both orders and the prescribed neutral specialization are checked. This proves the implication, including the equivalence under containment. Existence of the joint coefficients and containment are separate. |
| [#117](https://github.com/jiajunma/unipotentrepn/issues/117) | Closed | [Product chart and generators](../../CombUnipotent/Howe/RealCharts.lean), rescaled differentiation in HW18, compact window bounds and iterated cancellation in HW19, and [the single-window Taylor estimate](../../CombUnipotent/Howe/TaylorNative.lean) in HW22. No restriction on rank or cancellation order. |
| [#181](https://github.com/jiajunma/unipotentrepn/issues/181) | Closed | [Paired duality](../../CombUnipotent/Howe/PairedDuality.lean) proves the two uniqueness assertions and multiplicity on the completed product. [Paired labels](../../CombUnipotent/Howe/PairedLabels.lean) give the graph, and [contraction](../../CombUnipotent/Howe/PairedContraction.lean) is injective with a specified smooth dual. HW25. |
| [#186](https://github.com/jiajunma/unipotentrepn/issues/186) | Closed | [Inverse contraction](../../CombUnipotent/Howe/JointInverse.lean), [projective estimates](../../CombUnipotent/Howe/QuotientProjective.lean), the [simple head](../../CombUnipotent/Howe/PairedHead.lean) and [row comparison](../../CombUnipotent/Howe/PairedComparison.lean) are proved for a given smooth dual in HW25–27. |
| [#200](https://github.com/jiajunma/unipotentrepn/issues/200) | Closed | [The projection and isomorphism](../../CombUnipotent/Howe/Isotypic.lean), [source maps](../../CombUnipotent/Howe/SourceCoefficients.lean) and [source occurrence](../../CombUnipotent/Howe/SourceOccurrence.lean) are proved in HW28, with a supplied smooth dual. This compares smooth models only. |
| [#208](https://github.com/jiajunma/unipotentrepn/issues/208) | Closed | [Smooth partners](../../CombUnipotent/Howe/SmoothPartner.lean), [source duality](../../CombUnipotent/Howe/SourceDuality.lean) and [graph comparison](../../CombUnipotent/Howe/SourceGraph.lean) are proved in HW29 for all native covers. There is no specified-dual hypothesis in the source theorem. |
| [#234](https://github.com/jiajunma/unipotentrepn/issues/234) | Closed | [Quadratic Lie action](../../CombUnipotent/Howe/PolynomialOperators.lean), [full action laws](../../CombUnipotent/Howe/PolynomialLaws.lean) and [coefficients on the sheets](../../CombUnipotent/Howe/PolynomialSheets.lean) are proved in HW30. The vacuum derivative belongs to #230 and #231. |
| [#228](https://github.com/jiajunma/unipotentrepn/issues/228) | Closed | [polynomial_lie](../../CombUnipotent/Howe/PolynomialAction.lean) proves the [specified assertion](../../CombUnipotent/Howe/PolynomialStatements.lean) in HW31. The full quotient is realized without a length hypothesis. |
| [#229](https://github.com/jiajunma/unipotentrepn/issues/229) | Closed | [polynomial_compact](../../CombUnipotent/Howe/PolynomialAction.lean) proves the [specified assertion](../../CombUnipotent/Howe/PolynomialStatements.lean) in HW31. The full quotient is realized without a length hypothesis. |
| [#230](https://github.com/jiajunma/unipotentrepn/issues/230) | Closed | [vacuum_directions](../../CombUnipotent/Howe/PolynomialAction.lean) proves the [specified assertion](../../CombUnipotent/Howe/PolynomialStatements.lean) in HW31. The full quotient is realized without a length hypothesis. |
| [#231](https://github.com/jiajunma/unipotentrepn/issues/231) | Closed | [polynomial_differential](../../CombUnipotent/Howe/PolynomialAction.lean) proves the [specified assertion](../../CombUnipotent/Howe/PolynomialStatements.lean) in HW31. The full quotient is realized without a length hypothesis. |
| [#232](https://github.com/jiajunma/unipotentrepn/issues/232) | Closed | [realization](../../CombUnipotent/Howe/PolynomialAction.lean) proves the [specified assertion](../../CombUnipotent/Howe/PolynomialStatements.lean) in HW31. The full quotient is realized without a length hypothesis. |
| [#242](https://github.com/jiajunma/unipotentrepn/issues/242) | Closed | The [vacuum trace](../../CombUnipotent/Howe/VacuumScalar.lean), [lifted directions](../../CombUnipotent/Howe/VacuumCurve.lean) and [full quotient action](../../CombUnipotent/Howe/PolynomialRealization.lean) are verified together in HW31. |
| [#233](https://github.com/jiajunma/unipotentrepn/issues/233) | Closed | [Strictness for comparable symbol submodules](../../CombUnipotent/Howe/GoodAscending.lean) and [the full quotient](../../CombUnipotent/Howe/FullAscending.lean) are verified in HW32. Descending chains are tracked in #238. |
| [#50](https://github.com/jiajunma/unipotentrepn/issues/50) | Closed | HW30–32 prove [realization](../../CombUnipotent/Howe/PolynomialAction.lean) and the [ascending condition](../../CombUnipotent/Howe/FullAscending.lean). HW33–34 give [the length criterion](../../CombUnipotent/Howe/AlgebraicFull.lean). AC25–27 supply the compact multiplicities for all realizations. AC28 proves [finite length of the full quotient](../../CombUnipotent/AC/RealizedLength.lean) and removes the length input from 8.5 and 8.17. |
| [#238](https://github.com/jiajunma/unipotentrepn/issues/238) | Closed | [Algebraic length](../../CombUnipotent/Howe/AlgebraicCriterion.lean) and the [application to the full quotient](../../CombUnipotent/Howe/AlgebraicFull.lean) in HW33–35 use a uniform detector on every nonzero subquotient. AC28 supplies the application with finite compact multiplicities. |
| [#277](https://github.com/jiajunma/unipotentrepn/issues/277) | Closed | [The ambient polynomial on all factors](../../CombUnipotent/Howe/AlgebraicTensorStatement.lean) is proved in HW34–35, including dimension zero and arbitrary quotient coordinates. |
| [#278](https://github.com/jiajunma/unipotentrepn/issues/278) | Closed | [A common compact topology and lifted axes](../../CombUnipotent/Howe/CompactDirectionStatement.lean) are proved in HW33–35 for all classical covers. |
| [#279](https://github.com/jiajunma/unipotentrepn/issues/279) | Closed | [Locally finite algebraic convolution](../../CombUnipotent/Howe/AlgebraicAveragesStatement.lean) in HW34–35 applies to all compact groups with finite positive Haar measure. |
| [#265](https://github.com/jiajunma/unipotentrepn/issues/265) | Closed | [Reversal](../../CombUnipotent/Howe/ReversedPair.lean), [target occurrence](../../CombUnipotent/Howe/TargetDuality.lean) and the [graph on both occurrence sets](../../CombUnipotent/Howe/OccurrenceGraph.lean) are proved in HW36 for the normalized smooth pairs of #27. |
| [#272](https://github.com/jiajunma/unipotentrepn/issues/272) | Closed | HW37 proves the [algebraic column criterion](../../CombUnipotent/Howe/HoweOfColumns.lean). The conditional statement includes the simultaneous orbit spans for both transports. |
| [#273](https://github.com/jiajunma/unipotentrepn/issues/273) | Closed | HW38 proves [compact transport](../../CombUnipotent/Howe/AlgebraicTransport.lean) from the explicit lowest-degree condition of #274. Both sheets are included. |
| [#275](https://github.com/jiajunma/unipotentrepn/issues/275) | Closed | HW37 proves [descent](../../CombUnipotent/Howe/AlgebraicDescent.lean) on the full algebraic quotient and the [head theorem](../../CombUnipotent/Howe/AlgebraicHead.lean) under algebraic Howe uniqueness. |
| [#271](https://github.com/jiajunma/unipotentrepn/issues/271) | Closed | HW39 discharges the degree hypothesis of HW38 and proves the [algebraic correspondence and the simple head](../../CombUnipotent/Howe/AlgebraicHowe.lean) for all the indicated full models. |
| [#274](https://github.com/jiajunma/unipotentrepn/issues/274) | Closed | HW39 proves [lowest-degree transport](../../CombUnipotent/Howe/AlgebraicLowest.lean) and [generation](../../CombUnipotent/Howe/AlgebraicHarmonics.lean) on the polynomial space, with product averages on both compact groups. |
| [#296](https://github.com/jiajunma/unipotentrepn/issues/296) | Closed | HW40 constructs the [restricted dual](../../CombUnipotent/Howe/RestrictedDual.lean), [biduality](../../CombUnipotent/Howe/RestrictedBidual.lean) for finite compact multiplicities and the [simple dual](../../CombUnipotent/Howe/RestrictedSimple.lean). |
| [#298](https://github.com/jiajunma/unipotentrepn/issues/298) | Closed | HW41 proves the [tensor contraction equivalence](../../CombUnipotent/Howe/PairedEquivalence.lean), [multiplicity one](../../CombUnipotent/Howe/AlgebraicMultiplicity.lean), the [head comparison](../../CombUnipotent/Howe/PairedAlgebraicHead.lean) and the [source occurrence criterion](../../CombUnipotent/Howe/PolynomialOccurrence.lean). |
| [#308](https://github.com/jiajunma/unipotentrepn/issues/308) | Closed | HW42 proves [exchange](../../CombUnipotent/Howe/OppositeModel.lean) with the two phase factors and [duality on both polynomial occurrence sets](../../CombUnipotent/Howe/PolynomialGraph.lean). |
| [#264](https://github.com/jiajunma/unipotentrepn/issues/264) | Closed | HW43 proves the [vacuum comparison](../../CombUnipotent/Howe/VacuumComparison.lean) and [existence on the prescribed stages](../../CombUnipotent/Howe/VacuumModel.lean). It includes all the source relations. Omitting the compact infinitesimal relations is #346. |
| [#342](https://github.com/jiajunma/unipotentrepn/issues/342) | Closed | HW44, HW47–49 prove the [first projection](../../CombUnipotent/Howe/ProjectionToSmooth.lean) onto the finite part of the actual smooth lift. The two actions, kernel, pure formula and [AC33 application](../../CombUnipotent/Howe/RealComparison.lean) use the prescribed covers. |
| [#343](https://github.com/jiajunma/unipotentrepn/issues/343) | Closed | HW45, HW47–49 give the [second projection](../../CombUnipotent/Howe/ProjectionToIntegral.lean), the corrected convergent case and [restriction of the given map](../../CombUnipotent/Howe/StepRestriction.lean), including the zero quotient. [AC33 uses these two maps](../../CombUnipotent/Howe/ProjectedCycles.lean) with independent good filtrations. |
| [#349](https://github.com/jiajunma/unipotentrepn/issues/349) | Closed | HW46 proves [rational continuation](../../CombUnipotent/Howe/CompactExtension.lean) and [extension on the actual compact-finite vectors](../../CombUnipotent/Howe/FiniteCompactExtension.lean) on both covers, including mixtures of the two deck characters. |
| [#350](https://github.com/jiajunma/unipotentrepn/issues/350) | Closed | HW47 proves [the full differentiated action](../../CombUnipotent/Howe/FiniteDerived.lean) on compact-finite vectors, including both bracket and covariance, both kinds of directions and agreement with the real derivatives. |
| [#348](https://github.com/jiajunma/unipotentrepn/issues/348) | Closed | HW48 proves [existence and uniqueness on the two factors](../../CombUnipotent/Howe/PairCoordinates.lean), both chain conditions and [the coordinate-free application](../../CombUnipotent/Howe/NativeProjections.lean) of HW44–45 to the actual source. |
| [#376](https://github.com/jiajunma/unipotentrepn/issues/376) | Closed | HW50 constructs the [polynomial projection and kernel](../../CombUnipotent/Howe/PolynomialKernel.lean) and [the first arrow for a single step](../../CombUnipotent/Howe/HistoryProjection.lean) with an arbitrary finite-length source mapping onto the actual compact-finite module. |
| [#379](https://github.com/jiajunma/unipotentrepn/issues/379) | Closed | HW51 proves [sign transport and independence of the vacuum exponent](../../CombUnipotent/Howe/TransportSign.lean), including the invariant submodules, projections, [comparison with smooth twists](../../CombUnipotent/Howe/SignCoordinates.lean) and both prescribed row signs. |
| [#394](https://github.com/jiajunma/unipotentrepn/issues/394) | Closed | HW52–53 give [algebraic existence](../../CombUnipotent/Howe/AlgebraicHistory.lean), finite length and [both projections](../../CombUnipotent/Howe/HistoryRestriction.lean) at every painting. The initial line, pure formula, twists and restriction of the given continuous quotient are included. |
| [#402](https://github.com/jiajunma/unipotentrepn/issues/402) | Closed | HW54 [pulls the filtration back](../../CombUnipotent/Howe/FiniteFiltration.lean), proves [the graded comparison](../../CombUnipotent/Howe/FiniteGraded.lean) and [computes the full mixed class](../../CombUnipotent/Howe/FiniteReading.lean) in the given coordinates. [Kernel subtraction](../../CombUnipotent/Howe/HistoryReading.lean) applies this to the two analytic rows. |
| [#412](https://github.com/jiajunma/unipotentrepn/issues/412) | Closed | HW55–58 prove [the algebraic estimate](../../CombUnipotent/Howe/AlgebraicUpper.lean) and [equality from an integral weak lower bound](../../CombUnipotent/Howe/HistoryWeak.lean), with [zero top classes for the two projection kernels](../../CombUnipotent/Howe/HistoryKernels.lean) in every compatible filtration. |
| [#460](https://github.com/jiajunma/unipotentrepn/issues/460) | Closed | HW63–66 construct [the two fibres](../../CombUnipotent/LeviExtension/LatticeFibre.lean), prove [uniformity](../../CombUnipotent/LeviExtension/LatticePower.lean) and [finite length](../../CombUnipotent/LeviExtension/LatticeLength.lean), and [derive the auxiliary test condition from the original multiplicities](../../CombUnipotent/LeviExtension/LatticeSpecialization.lean). This is the lattice implication of C6 under the stated axis hypotheses. |
| [#487](https://github.com/jiajunma/unipotentrepn/issues/487) | Closed | HW67–69 [select the minor](../../CombUnipotent/LeviExtension/ColumnChoice.lean), [factor the determinant](../../CombUnipotent/LeviExtension/ColumnLocal.lean) and prove [finite generation at the chosen parameter](../../CombUnipotent/LeviExtension/LatticeColumns.lean) from the shifted columns on the given compact realization and generation of the smaller lattice. |
| [#504](https://github.com/jiajunma/unipotentrepn/issues/504) | Closed | HW70–72 prove [the punctured isomorphisms](../../CombUnipotent/LeviExtension/AxisOperator.lean) and [the compact generation implication on free blocks](../../CombUnipotent/LeviExtension/LatticeFreeBlocks.lean). The hypotheses retain both generation tests for the two axes. The singular inducing fibre itself uses just the first. |
| [#510](https://github.com/jiajunma/unipotentrepn/issues/510) | Closed | HW73–75 [recover the punctured block from its unit value](../../CombUnipotent/LeviExtension/AxisPoint.lean) and [deduce both identifications](../../CombUnipotent/LeviExtension/LatticeLifts.lean) on one finite homogeneous enlargement. The initial generation condition is only at the semisimple point. |
| [#524](https://github.com/jiajunma/unipotentrepn/issues/524) | Closed | HW76–78 identify the [operator span](../../CombUnipotent/LeviExtension/LiftLieSpan.lean) and give [one finite family](../../CombUnipotent/LeviExtension/LatticeFamily.lean) for the scaled operators, compact projections and both punctured maps. |
| [#531](https://github.com/jiajunma/unipotentrepn/issues/531) | Closed | HW79–82 prove [local generation](../../CombUnipotent/LeviExtension/LineHull.lean) and [the finite family application](../../CombUnipotent/LeviExtension/LineFamily.lean) using the local line and split compact coordinates. |
| [#541](https://github.com/jiajunma/unipotentrepn/issues/541) | Closed | HW83–86 compare the [point quotient and polynomial action](../../CombUnipotent/LeviExtension/SymbolCoordinates.lean), then use [one set of lifts](../../CombUnipotent/LeviExtension/SymbolFamily.lean) for every block and the local family. |
| [#553](https://github.com/jiajunma/unipotentrepn/issues/553) | Closed | HW87–90 use [finite compact convolution](../../CombUnipotent/LeviExtension/BaseFinite.lean) and [the whole stabilizer](../../CombUnipotent/LeviExtension/BaseInvariant.lean) to prove the base invariant algebra identity in C5. |
| [#569](https://github.com/jiajunma/unipotentrepn/issues/569) | Closed | HW91–94 identify the [compact Levi](../../CombUnipotent/LeviExtension/WittBase.lean) and [recover the two Laurent coordinates](../../CombUnipotent/LeviExtension/WittLaurent.lean) on the given classical cover. |
| [#579](https://github.com/jiajunma/unipotentrepn/issues/579) | Closed | HW95–97 prove [CF2](ac/compact-generation.md#cf2-replacing-the-coefficients-of-a-relation) by the [actual compact Levi mean](../../CombUnipotent/LeviExtension/MeanLevi.lean) and [scalar replacement in relations](../../CombUnipotent/LeviExtension/MeanCovariance.lean). |
| [#430](https://github.com/jiajunma/unipotentrepn/issues/430) | Closed | HW59–62 [construct the selected entry](../../CombUnipotent/Howe/PaintedEntry.lean), [apply it to the preceding integral row](../../CombUnipotent/Howe/PaintedStep.lean) and [deduce the painted equalities](../../CombUnipotent/Howe/PaintedEquality.lean) from the normalized section calculation. [The induction](../../CombUnipotent/Howe/IntegralInduction.lean) also accepts a single weighted estimate. The estimate is still open in #17. |
| [#580](https://github.com/jiajunma/unipotentrepn/issues/580) | Closed | HW98–109 prove [the two recoveries](../../CombUnipotent/LeviExtension/EffectiveWitt.lean), [finite generation in CF3](../../CombUnipotent/LeviExtension/EffectiveTheorem.lean) and the [unit](../../CombUnipotent/LeviExtension/EffectiveUnit.lean) and [Laurent](../../CombUnipotent/LeviExtension/EffectivePunctured.lean) cases. The action comparison for the actual charts belongs to #335. |
| [#618](https://github.com/jiajunma/unipotentrepn/issues/618) | Partial | HW110–113 prove [inverse restriction](../../CombUnipotent/LeviExtension/RestrictionComparison.lean) on scalar coefficients by [exact extension](../../CombUnipotent/LeviExtension/RestrictionRecovery.lean) and density. Tensor comparison and its covariance remain. |

### Worked examples in [#21](https://github.com/jiajunma/unipotentrepn/issues/21)

| Paper | Example | State | Evidence |
|---|---|---|---|
| A-3.2 | Painted diagram example | Proved | [`jams_3_2`](../../CombUnipotent/PaperExamples/Hook.lean) |
| A-3.4 | Painted bipartition example | Proved | [`jams_3_4`](../../CombUnipotent/PaperExamples/Hook.lean) |
| A-3.9 | Naive descent example | Proved | [`jams_3_9_counting_10_6`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-3.11 | Recoloring in B | Proved | [`jams_3_11`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-3.13 | Recoloring in D | Proved | [`jams_3_13_counting_10_7`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-12.4 | Unitary descent example | Proved | [`jams_12_4`](../../CombUnipotent/PaperExamples/Unitary.lean) |
| C-2.10 | Five-color painting example | Proved | [`counting_2_10`](../../CombUnipotent/PaperExamples/Rows.lean) |
| C-2.14 | Unitary painting of signature (6,5) | Proved | [`counting_2_14`](../../CombUnipotent/PaperExamples/Unitary.lean) |
| C-2.23 | Primitive pairs and a C bipartition | Proved | [`counting_2_23`](../../CombUnipotent/PaperExamples/CountingPairs.lean) |
| C-2.26 | B⁺ painting for SO(10,9) | Proved | [`counting_2_26`](../../CombUnipotent/PaperExamples/CountingPairs.lean) |
| C-2.28 | Eight labels for Sp₄(ℝ) | Conditional | [`sp4_packet`](../../CombUnipotent/PaperExamples/Sp4Packet.lean) |
| C-10.6 | Descent from the metaplectic cover of Sp₃₆(ℝ) | Proved | [`jams_3_9_counting_10_6`](../../CombUnipotent/PaperExamples/Descent.lean) |
| C-10.7 | Descent for SO(11,13) | Proved | [`jams_3_13_counting_10_7`](../../CombUnipotent/PaperExamples/Descent.lean) |

A-3.9 and C-10.6 share a calculation, as do A-3.13 and C-10.7.
The [blueprint](../src/chapters/paper_examples.tex) distinguishes the
orthogonal and special orthogonal groups in the respective papers.
For C-2.28 the [lists and cardinalities](../../CombUnipotent/PaperExamples/CountingPairs.lean)
are unconditional. The representation count requires the hypotheses of C-2.27.
The correction to A-12.5 concerns the tensor action and leaves A-12.4 unchanged.

## Completed kernel replays

### The original bad Cartan in Counting 6.10

For [#753](https://github.com/jiajunma/unipotentrepn/issues/753), CP610
checks the [geometric comparison](../../CombUnipotent/CountingProof/CartanPlaneCriterion.lean)
at 65fef42f045e. It works for every subgroup, so restriction to the
specified Cartan needs no classification. A projector recovers the given
plane without an invariant complement. The split test forgets the action.
The original B space has room for the plane even though it fails the
split test. The [proof](cartan-6-10.md) specifies the rank and the
covering maps. Constructing and classifying the replacement action is
[#755](https://github.com/jiajunma/unipotentrepn/issues/755).

Job 4908426 checked the actual statements, both projection conventions,
18,811 declarations in the isolated import tree of 464 modules including
its root, 45 blueprint references and all ten [translation types](counting_authors.tsv).
The author table records eight Kimi translations and two Codex takeovers.
The 37 theorem roots have no path to a field of `LocalAssumptions`.
Job 4908427 loaded that class separately for the diagnostic. The proof
itself has no such import. Fresh replay on job 4908370 used only the
permitted axioms. Job 4908450 produced the 45 receipts.

### Signed chains and the paired bad heights

Issue #676 gives both signed sums for a primitive diagonal unit
in the finite chain calculation. Modulo two the contribution of a
pair of lengths $d,l$ is $\min(d,l)-dl$. Summing gives the parity
of a column prefix after the ambient correction. Comparing successive
height cuts gives the paired bad rows in both directions. The signing
test is independent of this parity and descends through deletion of
the doubled bad list. The matrix comparison is #684. The character
and detection steps of #562 remain open.

At `21335b284c31` job 4905643 replayed 176 theorems and 11 definitions
of GCUJ1 in 18 modules with no replay cache hits. Only the standard
three axioms occurred. Job 4905583 checked the 176 theorem types,
the chapter and the closure of 8,829 declarations in 98 imported
modules. The registration class was absent. All 13,383 library
modules were reachable. Job 4905686 matched all 100 inputs and
checked the proof attributions. After integration of the signed Hom
calculation, job 4905697 checked all 677 chapter inclusions and
strict coverage of all 13,404 modules.

### The minimal dual partition on both unitary rows

For #630 the real and imaginary directions of every mixed pair
satisfy the adjoint identities of #621. With a single common
weight from #623, the growth estimate of #624 applies to the
endpoint form of #598 in either block order. The compact estimates
of #625 then give invariance by #626 on the given action. Together
with the low dimensions, compact cases and the ordinary obstruction,
this proves unitarity at $[N-1,1]$ for every signature and sector.
For #321 it remains to treat positive block sizes, $N\geq 3$,
even $N$ in the genuine sector, and partitions of length at least
two distinct from $[N-1,1]$.

At `d5b63e3b2b2f` job 4904835 replayed all 46 theorems and two
definitions in the 12 modules of GJET1 without replay cache hits.
Only the standard three axioms occurred. Job 4904777 checked the
chapter, the 46 theorem types and the closure of 96,610 declarations
in 6,358 imported modules. No registration field was reachable.
Job 4905081 matched all 6,360 inputs and checked proof attributions.
After integration of the character-space changes, job 4905123
checked all 676 chapter inclusions and coverage of 13,335 modules.
With the independent cycle and orbit changes, job 4905151 checked
the same 676 inclusions and strict coverage of all 13,365 modules.

### Unitarity from rapid decay on compact sets

For #626 the compact integrals of the normalized forms sum to a
continuous positive form. Differentiation of each finite sum
cancels every interior term. The last two levels control the
derivative uniformly on compact time intervals, so the mean
value theorem gives invariance in the limit. Compact averaging
and the lifted polar path extend invariance to the full group.
Simplicity removes the radical. This works in either block order.
It uses the two adjoint identities, the level conditions, positivity
somewhere at level zero and rapid decay on each compact set.
Issue #630 supplies these inputs for the minimal packet.

At `38f72c3138d7` GJES1 covered 127 theorems and six definitions
in 24 modules. Job 4904266 replayed all 133 declarations without
replay cache hits. Only the standard three axioms occurred.
Job 4904244 checked the chapter, the 127 theorem types and the
closure of 95,804 declarations in 6,203 imported modules. No
registration field was reachable. Job 4904310 checked the 6,205
inputs and proof attributions. After integrating the independent
signed length changes, job 4904332 checked all 675 chapter
inclusions and strict coverage of all 13,279 library modules.

### Polynomial growth of the weighted masses

For #624 the two weak derivatives give a bound for a truncated
mixed product. Absorbing the mixed terms before removing the
cutoff gives a scalar recurrence. Iteration bounds every mass by
the initial mass times a power of the level plus one, with one
exponent for all vectors. The initial moment needed for this
argument follows from moderate growth and the corresponding
height integral. The measured lines, level conditions and the
weight hypotheses are explicit. Their application to the signed
groups is proved in #630.

At `d3780e34cab9` GJEB1 covered 110 theorems and seven definitions
in fifteen modules. Job 4903293 replayed all 117 declarations without
replay cache hits. Only the standard three axioms occurred. Job
4903507 checked the chapter and the closure of 37,519 declarations
in 1,753 imported modules. The registration class was absent. Job
4903516 matched the 1,755 inputs in the integrated source tree
and checked the proof attributions. After the independent Howe
update, job 4903543 checked all 674 chapter inclusions and strict
coverage of all 13,202 library modules.

### Entry covariance and rapid decay

For #625 conjugating the weak one-parameter subgroups determines the
matrix units on the given representation. The inverse projection
occurs on the left when the block trace moves past the action.
The bound over a fixed compact group subset passes to a finite union
of compact vector images. One step increases the power on the left
and keeps the polynomial exponent on the right. This proves rapid
decay for either block order, including the two-vector and boundary
estimates. The level properties and initial polynomial bound are
explicit inputs. Issue #626 uses these bounds to prove full invariance.

At `8cf60c60f25a` GJED1 covered 91 theorems and three definitions
in eleven modules. Job 4903317 replayed all 94 declarations without
replay cache hits. Only the standard three axioms occurred. Job
4903207 checked the chapter and the closure of 50,770 declarations
in 2,956 imported modules. The registration class was absent and
strict coverage reached all 13,183 library modules. Job 4903410
checked the 2,958 input files and all proof attributions.

### The extremal form on the given genuine action

For #598 the annihilation and the weak velocities refer to the
same differential extracted from the special action at [N−1,1].
For N ≥ 3 the two dual endpoints give opposite first-block weights.
The negative case reverses the order. The compact average is continuous,
nonnegative on the diagonal and strictly positive at some vector.
It has both compact adjoints and the corresponding off-block vanishing.
There is no extra lower bound on either block size. The polynomial bound in #624
and the covariance estimate in #625 give the analytic estimates
for the successive forms. The invariant metric is constructed in #626. Issue #630 applies it
to the special action.

GJEF1 at `e7b1bfda2db5` covered 40 theorems in seven modules.
Job 4902683 replayed every target with no replay cache hit and only
the standard three axioms. Job 4902587 checked the chapter and
audited 95,180 declarations in 6,117 imported modules. The registration
class occurs among the imports, but no target reaches any of its
49 fields. Strict coverage reached all 13,166 library modules.
Job 4902744 matched 6,119 inputs and checked the proof attribution.

### A common weight on the two signed groups

In #623 the full group is closed in the product of matrix and
scalar units. The phase belongs to the unit circle, and evaluation
of the two regular operators at the identity recovers the projected
matrix and its inverse. The proper graph gives a single positive
inverse power with compact positive superlevels. The same exponent
controls the squared reindexed height of the prescribed order and
all relative estimates for a finite family of signed exponential
lines. Both phases and empty blocks are included. The bound on
the successive forms is proved in #624.

At `5341af263217`, GJDW1 covered 66 theorems and two definitions
in eight modules. Job 4902282 replayed all 68 declarations without
replay cache hits and with only the standard three axioms.
Job 4902272 checked the chapter and the closure of the targets.
The registration class was absent from the 1,656 imported modules
with 36,914 audited declarations. Strict coverage reached all
13,159 library modules. Job 4902312 checked the 1,658 input files
and the attribution of all proof bodies.

### Two exclusions at the dual parameter [N−1,1]

For #520 the compact paths preserve one compact set. The sum of
the two families of squares at a normalized coefficient maximum
has nonpositive real part. On the differential of the same special
action its scalar has strictly positive real part. This rules out
the quaternionic case in every positive rank. The residual linear
equivalence preserves the real range. For #559 the two ordinary
circle returns and both skew paths act on the same representation.
The shifted root product and the commutator contradict the
existence of the common nonzero finite compact subspace in every
signature of total size at least three. The residual equivalence
retains the even genuine range and leaves U(1,1) to its earlier proof.
Issue #630 resolves the retained family at this parameter.

At `1f147da7bfd7`, GJQH1 and GJUO1 each covered nine theorems
in three modules. Jobs 4901968 and 4901974 replayed them without
replay cache hits, with only the standard three axioms. At
`7e203307523b`, job 4902107 checked the chapters, audited
95,729 declarations in 6,223 modules, checked all 49 fields of
`LocalAssumptions` without a dependency and found strict coverage
of 13,151 library modules. Job 4902108 matched 6,225 input files
and the attribution and proof bodies of all 18 declarations.

### Successive forms for the two block orders

Issue #621 starts from a continuous positive semidefinite form at
weight max(p,q)/2 with the compact adjoints and the specified
vanishing. In `Minimal.successive_forms` all levels have the two
compact adjoints. The ordered product gives the difference of the
two normalization factors in the bracket term. The cross adjoint
includes the first step, where the other term vanishes. Reversing
the slots uses Hermitian symmetry. The statement allows empty
blocks. The initial form, convergence and integration to the group
remain separate steps for #321.

At `5f2e7914ab7f`, batch GJSF1 replayed 72 theorems and five
definitions in nine modules in job 4901631. All replay cache hits
were false and the axioms lay in the standard three. At
`d00f5bb2e1be`, job 4901668 checked the chapter and declarations,
found no `LocalAssumptions` registration in the imported environment
and audited 37,297 declarations in 1,722 modules. Job 4901689
matched the 1,724 input files and all proof bodies with the
reviewed commits. Integration at `da4cab316f98` left these inputs
unchanged. Job 4901811 checked the chapter references and strict
import coverage of all 13,145 library modules after integration.

### Transfer of the shifted minors

In #516 the singleton-first list and the prescribed doubled list at
[N−1,1] have the same full central character, including the repeated
zero for even N. The annihilator of the cyclic span lies below the
maximal ideal for this character. Theorem `Minimal.killed_minor`
therefore gives the shifted equations on the given module for every
N ≥ 2. The argument uses only the annihilator test on a nonzero
space. The applications to the quaternionic and signed unitary
groups are separate steps in #320 and #321.

Batch GJMK1 at `a1c31a63f133` covers 48 theorems in five modules.
Job 4900514 replayed every module without a replay cache hit.
All axioms belonged to the standard three. At `762149826a38`,
job 4900515 checked the statements and chapter, traced each target
against all 49 fields of `LocalAssumptions` with no dependencies
and audited 94,749 declarations in 6,037 imported modules. Strict
coverage reached all 13,122 library modules. After the attribution
checker learned the exact `JAMS.Minimal` namespace in `16b57a4476c0`,
job 4900559 matched the same 6,039 input files and all 48 proof
bodies to the reviewed sources and commits.

### Lie subquotients and finite classical pieces

Issue #662 transfers the annihilator to a quotient of a Lie-stable
subspace by checking the Lie generators and extending to the whole
enveloping algebra. The source subspace can be infinite dimensional.
For a special type A witness a nonzero finite Lie subquotient exists
exactly for at most one dual part. In #659 a nonzero finite Lie
subspace in the six classical rows forces the principal parameter and
excludes positive metaplectic dimension. The converse gives finite
dimension and unitarity. The orthogonal plane uses the explicit scalar
in place of the general sign argument. Unitarity outside these ranges
is still required by #19 and #322.

GJSQ1 and GJCO1 at `4325b3965619` cover 96 theorems and five definitions
in twelve modules. Fresh jobs 4900211 and 4900223 had no replay cache
hits. Job 4900274 matched all 6,347 input files and all proof bodies to
the sources and attribution records. Each axiom list was contained in
the standard three. Job 4900224 checked types, defining equations and
both chapters at `d1084c4cb27c` and found no dependency on the 49 fields
of `LocalAssumptions`. It audited 96,409 declarations in 6,345 imported
modules. Strict source coverage reached all 13,117 library modules.

### Finite dimension in type A and the genuine cover

Issues #660 and #661 concern an action already satisfying the special
annihilator condition. In the four type A rows finite dimension is
equivalent to at most one part in the dual partition. A genuine action
of positive total size admits neither a nonzero finite Lie subspace nor
a single-row parameter. The first return of a coordinate circle is the
deck involution, including when the positive block is empty. Total size
zero is separate. These results leave the infinite-dimensional
unitarity questions of #19 and #321 open.

At `8393bc94ca62`, GJDK1 and GJAF1 cover 72 theorems in eight modules.
Jobs 4900092 and 4900091 replayed all eight without replay cache hits.
Job 4900146 matched the 6,090 input files and the 72 proof bodies to
the integrated revision and translation records. Each axiom list is a
subset of the standard three. Job 4900084 checked the statements and
both chapters, found no dependency on any of the 49 fields of
`LocalAssumptions` and audited 95,026 declarations in the 6,088 imported
modules. Strict source coverage reached all 13,105 library modules.

### The classical scalar and its sign on finite Lie subspaces

Issues #656 and #657 use the projected generators and the full invariant
algebra of (2.1). For every list of the prescribed length the ordered
quadratic element acts on a module satisfying the given annihilator test
by half the difference of the two squared norms in doubled coordinates.
The statement on the original six rows retains the adapted basis,
derivative and annihilator. The sign argument uses only a finite
Lie-stable subspace of the given action. It excludes the orthogonal
plane, where the unrestricted sign assertion would fail. The application
to half-neutral parameters on that plane and the classification of
finite pieces are tracked in #659. General unitarity remains open in #322.

GJCP1 at `439fba4fa5e2` and GJCQ1 at `456cd09d28d6` cover 57 theorems
and five definitions in eleven modules. Jobs 4899630 and 4899651 replayed
each module without replay cache hits. Job 4899717 compared the frozen
sources with the integrated tree, checked the 1,754 input files and
matched all proof bodies to the translation records. The only axioms
were the standard three or a subset. Job 4899716 checked the types and
defining equations independently, inspected project dependencies and
checked the two chapters at `d044ded2ad6b`. The compiled import closure
did not contain `LocalAssumptions`. Strict source coverage reached all
13,058 library modules at that revision.

For #605, GJPC1 applies to the five nonmetaplectic classical rows,
including zero ranks. The explicit scalar action is a member, and the
criterion on one-parameter subgroups proves unitarity of every member.
The six-row statement still requires the other orbits and the
metaplectic case in positive real rank. The Howe integration changed
12 files and added 537 inputs to the import closure. Job 4899303
therefore supersedes the earlier replay 4897292. At `0b75c7b97dfa`,
job 4899268 checked the seven statements, imported axioms, chapter
references and transitive dependencies, including the 49 remaining
registration fields. The reduction reached 6,773 project constants
in 827 modules without a registration dependency. Job 4899444
matched the fresh evidence, all 6,286 inputs and the proof credits.

For #655, GJCD1 proves finite dimensionality on the given space.
At real rank zero the standard group is compact. For a simple smooth
moderate action one adapted basis with zero differential suffices,
by the compact image comparison. Neither argument assumes that the
underlying group is connected. At `21c71da94a05`, job 4899372 checked
the six statements, their axioms, strict import coverage and the
chapter references. The compiled import closure contains no
`LocalAssumptions` class. The two applications reached 4,983 and 5,130
project constants respectively without a registration dependency.
Job 4899400 matched all 2,857 inputs, the fresh replay and proof credits.
Excluding finite subspaces for nonprincipal orbits still needs #656 and #657.

For #645, #646 and #631, jobs 4899086, 4899149 and 4899131 replayed the
18 modules of GJCI1, GJCB1 and GJCS1. Job 4899179 checked independent
statements for the 66 proofs and the seven definitions, imported axioms,
chapter references and transitive dependencies. None of these targets
depends on a registration field. Job 4899408 matched the three fresh
replays, all 1,813 inputs and proof credits at `c3e76cb1ce4c`.
The three chapters and their declarations agree with the checked copies.
Strict coverage reached all 13,039 project modules on that revision.
The bracket includes its antidiagonal multiplicity. The metaplectic
defect is strict in positive dimension. Evaluating the contraction
on a special action and bounding its scalar are left to #656 and #657.

For [#14](https://github.com/jiajunma/unipotentrepn/issues/14), D82M at
`a6346bb220d3` constructs the [isomorphisms](../../CombUnipotent/Specht/CartanModuleD.lean)
for the type D induction in Counting 8.2. For a nonempty c-block the map
takes a generator to the pair of its classes for the two characters in
D82. The inverse uses the half sum and the half difference for any
element odd on the c-block. For an empty c-block the map preserves
each generator. The maps intertwine the full signed action.

Fresh job 4900555 checked six definitions and six theorems with no
replay cache hit. The restricted isomorphisms in `cartan_module_comparison`
matched `cartanModuleSpec`. Job 4900723 audited the 380 project modules
under a single-import root and checked the twelve blueprint references.
Only `propext`, `Classical.choice` and `Quot.sound` occur. No
`LocalAssumptions` input is used. The identification of the corrected
sum with the real coherent continuation module remains open.

For [#14](https://github.com/jiajunma/unipotentrepn/issues/14), D82 at
`ad6f4c5f4902` proves the [type D comparison](../src/chapters/branching.tex)
in Counting 8.2 for all five block sizes. When the c-block is nonempty,
the printed formula adds a second induction. Its inducing character
is multiplied by the product of signs on the c-block.
The twist is trivial on the actual stabilizer exactly when the s, r and d
blocks are empty. In that case the printed term doubles every Hom dimension.

Job 4899170 replayed the new module without a replay cache hit and
inspected six theorems and four definitions. The type of
`cartan_discrepancy` matched `cartanDiscrepancySpec`, stated directly
with the two induction maps, restriction and Hom spaces. Job 4899344
audited the 376 project modules in this import closure with a single-import
root and checked the ten blueprint references. Job 4899348 also
checked the integrated chapter links and the D82 records. Only `propext`,
`Classical.choice` and `Quot.sound` occurred. There is no
`LocalAssumptions` input. The [paper proof](../../../papers/BMSZ_counting_D.pdf)
also derives the stabilizer from real Cartans and proves (3.14) at $\nu=\check h/2$
on the required orbit range. The real and wall comparisons still need
Lean proofs for the full count in 2.27.

For #632 the projection in GJCF1 acts on the original defining matrix.
It works for every orthogonal dimension and every even symplectic
dimension. Job 4897003 checked the 14 theorem types, all 17 chapter
declarations, strict coverage and imported axioms at `0a5f660aad4f`.
The 29 project modules do not import the registration module.
Job 4897022 matched sources, proof credits and the fresh replay.
Use the projection for the invariant in #645 and brackets in #646.

For #607, GJZA1 covers the path test and scalar example at `6c72976e25f0`.
Job 4896869 checked coverage, four expected theorem types, imported axioms,
the chapter and the 50 registered fields. The transitive review reached
4,998 project constants in 455 modules for `native_trivial_zero` without
LocalData or LocalAssumptions. Job 4896925 matched the sources, authors
and fresh replay. Genuineness on the metaplectic cover is a separate
condition. The nonmetaplectic membership statement is in #605.

For #587, GJAG1 checks the zero-weight specialization of the invariant ideal.
Job 4896868 checked coverage, eight expected theorem types, imported axioms,
the chapter, field paths and project constants at `6a69120affdc`.
No path reaches the 50 registered fields. The signature criterion reaches
1,574 project constants in 327 modules without LocalData or LocalAssumptions.
Job 4896926 matched the fresh replay, source files and authors.
The general test retains its weight and kernel hypotheses. The signature
test discharges the kernel condition using #449. The application is #605.

For #313, GJFN2 covers four definitions and six theorems at `295613235659`.
This replay supersedes GJFN1 (4896628) after changes in 98 dependencies
on main including removal of the smooth length field (#393 and #436).
Job 4896762 checked strict coverage, the expected theorem types, imported
axioms, the blueprint and all 50 registered fields. The dependency search
in types and values for `annihilator_iff` reached 7,270 project constants
in 911 modules. For `theorem21_ideal_iff` it reached 7,278 in 915 modules.
Neither search reached the registration module, LocalData or LocalAssumptions.
The only axioms were propext, Classical.choice and Quot.sound. Job 4896909
matched the sources, fresh results and authors. Job 4896703 checked the
author tool on the two exact namespaces and the previously credited proofs.
The ideal and derivative comparison leaves unitarity open in #320–#322.

For #500, HWC1 transports both chain conditions through transposition of compact kernels. The reciprocal case follows by interchanging the adjoint factors. Together with HWL3 this proves both characters on any specified Siegel problem. The general scalar constructor does not include all the data of that problem. HSC1 and HSC2 treat all the additional planes directly.

For #317 and #560, HWC1 constructs complete smooth representatives by transport on each valid chart and keeps the old label system elsewhere. Both oscillator actions agree on the prescribed admissible pairs. Existence and uniqueness of a match for an old valid label are equivalent to the Casselman–Wallach condition on its pullback. No assumption about the old atlas is used. HWC2 applies closure, the graph in both directions and multiplicity one to the same quotient tower. Together with the earlier series, scalar and ambient results, this completes the real Howe calls of #317. It leaves the paper-specific lift and cycle identifications separate.

For #572, inverse image under a complex algebra isomorphism preserves and reflects containment of the central kernel and maximality among proper two-sided ideals. Apply the inverse isomorphism to obtain uniqueness and identify the selected ideal. DLT1 covers all three matrix families at every dimension of the matrix theorem, including zero. The character is on the full center, including in even orthogonal type. No analogous uniqueness for the invariant subcenter is used.

For #585 the principal lists include the singleton in the even orthogonal partition at positive rank and the rank-zero cases. GJPR1 checks eight theorems. The declarations use twice the half-neutral parameter and compare every slot with twice rho. Job 4896682 checked strict coverage, the eight expected types, all imported axioms and the chapter at `3584d74f43b6`. Job 4896714 compared the sources, replay and proof credits. Membership and unitarity in the five rows are the application in #605.

For #584 the finite kernel and the actual compact subgroup are those of the native cover. Every operator comes from the compact subgroup without a connectedness restriction. The resulting form is on the original simple action. GJZP1 checks four theorems. Job 4896623 checked strict coverage, the four expected types, all imported axioms and the chapter at `6b7ad4b0ea41`. Job 4896664 compared the sources, replay and proof credits. The zero differential hypothesis is the remaining condition for the principal application in #605.

For #393, HWL1–4 cover 1,529 distinct declarations in 321 modules. Transport the native composition series back through a real chart at each valid signature, then choose representatives in that same atlas. Validity includes the permitted zero ranks. There is no assertion about excluded signatures. The revised `Tower.FromPairs.series` replaces the earlier HWT2 proof at `a415bab138` and uses the registered real chart condition directly. The old `smoothCategories` list, `smoothFinite` field and forwarding code are gone. Failures in intermediate snapshots exposed stale arguments to `WeylHistory` and `CenterApplication`, both checked in HWL4. In the diagnostic part of job 4896315, 262 of 1,024 theorem roots have no field path, including all 13 `Paper.Howe` roots. The normalized good-row application reaches 50 fields, down from 51. The reader in that job reported a blueprint cycle. Separating the atlas comparison from the quotient application resolved it. Job 4896413 on tree `a8c026df0b80` separately found 16 fields from `Paper.theorem_2_1` and `Paper.Row.count_and_form`, which already take row data. The two reductions of `Paper.Theorem21` have no field path. Neither count certifies an unconditional proof of Theorem 2.1. Job 4896405 built and audited the upstream integration but caught a duplicated Noetherian label in the reader. Job 4896479 on tree `221c307621bb` at `beaf7f40d0` then passed strict root coverage and the full build, audited 152,487 declarations including 110,651 theorems in 12,566 modules, and checked 58,089 distinct declarations and 6,328 tags across 627 chapters of the blueprint. The subsequent independent integrations on main are outside that snapshot.

For #500, HWL3 converts a finite bound on strict chains into both well-founded orders, including bound zero. The natural character on the actual chart of a `Family.SiegelProblem` satisfies this bound by the local comparison with `SiegelLength.bounds_all`. The field diagnostic for `actual_scalar_chains` in 4896315 found no path. This step alone leaves the reciprocal and scalar charts without a Siegel problem open.

For #499, HWL3 transports strict invariant inclusions along a closed embedding. Choose a maximal proper invariant subspace using the ascending condition, take the simple quotient and apply well-founded induction to the subspace. The zero object gives the empty series. Apply this construction in the generated category to the residual action of every phased diagram. Both `Object.length_of_chains` and `Images.ambient_length` have no field paths in job 4896315. The extension to arbitrary objects generated from it belongs to #437.

For #468, the full-group application of HWY1 is in HWL4. In `OrdinaryStandards.Family.identifies` the valid tower signature gives a series on the original ambient action. Membership transfers the actual terms to the target category. The supplied intertwiner identifies traces and `CharacterSpace.Block.of_simple_trace` compares this object with the irreducible label. The latter lemma reaches just character additivity and independence (4896413). `StandardSections.character` and `irreducible` each reach 13 fields (4896315). Length for a different induction model remains an explicit hypothesis on its own objects. There is no transfer of finite length by restriction to a subgroup.

For #555 the fixed algebra and stability both use the full group. The order calculation compares the two tests even for a zero module. The proof is independent of the further associated-variety characterization after (2.2). GJOI1 checks eleven theorems and three definitions. Job 4896321 checked coverage, expected types, axioms and the blueprint at `b24df9e33200`. Job 4896338 checked the sources, proof credits and replay against the merged center dependencies.

For #561, GJAD1 checks six results and two definitions. The derivative is constructed on the actual smooth space, including the two unitary projections and the quaternionic group of complex size twice its rank. The same derivative occurs in the length test and the additional predicate. Job 4896249 checked strict coverage, expected statements, permitted axioms and blueprint at `188406dd4e42`. Job 4896288 verified fresh evidence, sources and proof credits.

For #552, GJSG1 checks eight results. The phase distinguishes the other lift of the identity at every rank. The condition is vacuous in the ordinary rows. Job 4896201 checked strict coverage, expected statements, axioms and blueprint at `cad1b65ba823`. Job 4896206 checked the fresh evidence and attribution.

For #544 the isomorphism is on the given standard space. The sorted linear list and the reflected paired list, including a single residual zero in odd dual dimension, give the same doubled eigenvalues. GJNS1 verifies ten results. Job 4896196 checked strict coverage, expected statements, axioms and blueprint at `14a5df25a26e`. Job 4896204 compared the fresh replay, sources and proof credits.

For #535 the construction is made before choosing a partition or testing annihilation. Every native line of the original finite-length witness has the prescribed velocity, and its operator agrees on all vectors with the corresponding complex generator. GJND1 verifies seven theorems and one definition. Job 4896083 checked strict coverage, expected types, permitted axioms and the blueprint at `9a043ed8e96d`. Job 4896106 checked the replay, source and proof attribution.

For #530 the finite-kernel chart and the continuous path tests of #506 suffice for the Lie action. The product rule requires finite dimensionality only on the real matrix submodule. GJWB1 verifies three theorems. Job 4896011 checked strict coverage, expected statements, permitted axioms and the blueprint at `a9d5f752c043`. Job 4896042 checked the replay, source and authorship.

For #449 the full complex isometry group acts, including the disconnected orthogonal component. The annihilator calculation takes the enveloping action on a nonzero space as given. GJE3 verifies twenty-two theorems and one definition. Changes in the transitive imports, first in the shared tower and then in the distribution filtrations, required new checks after the successful jobs 4895629 and 4895858. Job 4895906 checked strict coverage, expected statements, permitted axioms and the blueprint at `b22c3b34ad9e`. Job 4896039 compared the replay, source and proof attribution.

For #525 the zero form is used on the target Lie algebra. All coordinates preserve the complex multiplication formulas of the packet tests. The existing `unitary_projection_columns` identifies the actual projection, and no second declaration is needed. GJTA1 verifies eleven new theorems and four definitions. Job 4895889 checked strict coverage, expected types, axioms and the blueprint at `e3e27a7f63c1`. Job 4895921 checked the replay and publication records.

For #522 reflection accounts for a second copy of the leading sum. Half the trace of the product with half the neutral diagonal gives exactly the functional of #440. The even-dimensional spectrum includes all zero entries with multiplicity. GJMT1 verifies fourteen theorems and two definitions. Job 4895861 checked strict coverage, expected types, axioms and all blueprint references at `bd9fd7b69775`. Job 4895873 checked the recorded proofs and replay evidence.

For #512 the adapted basis is arbitrary. The group, tangent velocities and scalar action derivatives are compared using one coordinate map. GJNA1 verifies eight theorems and two definitions. Job 4895797 checked strict coverage, theorem types, permitted axioms and blueprint references at `a0cceea6ade4`. Job 4895803 verified the replay and publication evidence. The unique complex action in these coordinates and the length axes are separate steps.

HWVI rechecks the seven import closures affected by the upstream moves of `tangentMatrix` and the quaternion coordinate maps after the full build for #436 and #453. This is a dependency check on the 23 affected declarations. The statement of the composition series and the hypotheses for character projection are unchanged.

For [#500](https://github.com/jiajunma/unipotentrepn/issues/500), HSC2 checks
[the even case](HOWE.md#even-positive-rank-on-an-ordinary-orthogonal-target)
and the combined theorem at bbf43dd70a93. For positive even common grade
in C and metaplectic type the row equations for words have an integral
coefficient matrix congruent to the identity modulo two. Thus every
coordinate word belongs to the closed subrepresentation generated by the
unit section. Translates and compact averages separate the fibers of the
graph map, which proves that the only closed invariant subspaces are the
endpoints. HSC1 covers the other grades and types. HWC1 gives the
reciprocal character. The two chain conditions now hold on the original
scalar constructor for all its parameters.

Job 4908405 checked the constructor and conclusion, audited all
6,419 modules of the isolated import tree with its root and
checked the 62 blueprint references. None of the 51 theorem roots has a
path to a field of `LocalAssumptions`. All 62 declarations use only
permitted axioms. The same job compared the elaborated types of the
11 [translated proofs](howe_authors.tsv) with their final statements,
including the two Codex takeovers.

For [#500](https://github.com/jiajunma/unipotentrepn/issues/500), HSC1 checks
[the given inducing plane](HOWE.md#scalar-generators-without-a-siegel-problem)
at 252574d9efd2. The diagram fixes the split signature and the normalized
power without a size or support assumption. For B and D use the compact
extension and the doubled Fischer coefficient, including the half-integral
shift. The skew calculation treats the quaternionic symplectic input.
The integral graph calculation gives the bounds one for quaternionic
orthogonal input and two for an ordinary graph of odd common grade.
The zero-dimensional case includes the kernel of a cover. HWC1 transports
the natural conclusion to the reciprocal character. HSC2 covers positive even
common grade in the C and metaplectic rows. Length
of the generated category and its character hypotheses are separate.

Job 4906236 checked the original parameters, both orders, each orthogonal
and quaternionic input and the zero case. The audit included the
6,405 modules of the isolated import tree with its root.
The reader checked 50 references and their dependencies. None of the
46 theorem roots has a path to a field of `LocalAssumptions`. All 50
declarations use only permitted axioms. Job 4906236 compared the
elaborated types of all 16 [translated proofs](howe_authors.tsv)
with the final statements, including two Codex takeovers.

For [#439](https://github.com/jiajunma/unipotentrepn/issues/439), HDBL1 checks
[the full and special categories](HOWE.md#finite-length-of-character-spaces-on-the-full-and-special-groups)
at 31506d39d2d0. Coset induction preserves the two topological maps and
exactness. Membership on the kernel is equivalent to closed embedding
in a smooth restriction. A series for the single oriented quotient
transfers to the reading without a length or quotient-closure hypothesis
on the entire reading. The ordinary and genuine split series retain the
forward test and closure at both ends. The quaternionic series uses the
full chart. The filtration and projection arguments take explicit trace
laws. They do not establish the normalized formula, the standard models,
the Vogan condition or the classification and count in Counting 9.3.

Job 4904640 checked the chart, subgroup and empty D applications, the 67
reader references and all 5,972 modules of the isolated import tree
including its root. None of the 59 theorem roots reaches a field of
`LocalAssumptions`. All 67 declarations use only permitted axioms.
Job 4904641 compared the elaborated types of all 14 [translated proofs](howe_authors.tsv)
with their final declarations, including three Codex takeovers. Job
4904642 checked equality with the old outside multiplicity, projection
and chart objects, then applied the results at the existing principal,
ordinary, quaternionic and oriented calls. Those earlier packet calls
retain their own registered inputs and are outside the 67 declarations.

For [#527](https://github.com/jiajunma/unipotentrepn/issues/527), HREST1 checks the
[sign kernel argument](HOWE.md#restricting-a-smooth-representation-to-a-sign-kernel)
at a50d2345cf3e. The projection of the closed relation on pairs is closed by
the smooth closed image theorem on the original cover. Neither length of
the restriction nor closedness of an arbitrary sum is a premise. The two
orders descend to the prescribed orthogonal map and its closed summands.
The empty D stage uses surjectivity of the determinant kernel inclusion.
Job 4903377 checked a separate quadratic character application, all 19 new
reader references and all 5,774 modules in the isolated import tree,
including its root. No path to a field of `LocalAssumptions` occurs for any
of the 16 theorems. Only the three permitted axioms occur. The two
[translation batches](howe_authors.tsv) supply nine proof bodies. Job 4903417
compared their elaborated types with the published statements in Lean.
HDBL1 supplies the category comparison. The trace and packet inputs to
Counting 9.3 remain separate.

For #468 HWY1 proves that a series on the chosen representative gives a series in a second category on the same group when the labels are members there. Induction keeps the original actions and exact maps, including the zero case. The theorem does not construct the input series or control restriction to a subgroup.

For #453 use the simple labels of the given filtration and apply additivity on those same short exact sequences after pullback. This avoids category length in the principal and single-ideal projection steps. The endomorphism must fix the original characters and kill the pulled-back ones. The oriented case with only an expansion still requires the individual series. HWX1 checks the qualified names in the production namespaces. HWX2 checks the revised projection and the affected principal, parabolic and fine callers. HWVX rechecks the remaining modules affected when the two import paths from #436 and #453 met. Across HWV1–3, HWX1–2, HWY1 and HWVX there were 166 distinct declarations. Job 4895167 on 4046f37462 built all 11,888 modules, audited 149,234 declarations and checked 5,988 tags in 595 chapters. Of 109 types and dependency searches, the real charts, catalog series, filtered projection and series transfer have no local field path. The fine filtered comparison reaches only character additivity and independence. The old good application still reaches 51 fields, including smooth length pending #393.

For #436 a real chart identifies the objects in both directions. Pull a given member to the native category, use its series and return every term and strict exact sequence along the inverse map. The atlas chooses the factor representatives without changing the top object. The two real target and atlas specializations include the zero representation. For an arbitrary catalog only valid signatures are covered. `SmoothAtlas` is an object comparison, not a proof of its own existence. HWV2 revisits the three definitions in HWV1 affected by #391 and the new theorem in RealChart. The shared callers changed again under #453 and are covered in HWVX. See [proof credits](howe_authors.tsv).

In #436 the category, length predicate, real chart and two further classes of objects were checked before splitting their proofs. HWV1 records definitions only. It supplies no length proof for the generated ambient category (#437) or an arbitrary distribution character space (#439, #453).

For #506 the topological group is T1, the action is strongly continuous on a polynormable space, the finite-dimensional matrix chart has finite kernel, all indicated exponentials and velocities lift, and every path admits its continuous weak derivative. GJWA1 verifies seven theorems. Job 4895748 checked strict coverage, theorem types, permitted axioms and blueprint references at `261134a00ead`. Job 4895792 verified the publication and replay evidence. The bracket on the original space is a separate calculation.

For #482 the calculation takes place in a finite-dimensional normed real algebra. It requires a continuous homomorphism for the existence of velocities and a topological group for conjugation. GJH1 verifies ten theorems and three definitions. Job 4895554 checked strict coverage, expected theorem types, permitted axioms and all thirteen blueprint references at `0271d8265477`. Job 4895584 compared the replay and the publishing records. The operators on the smooth representation still need a separate bracket proof.

For #488, GJTR1 checks five theorems. Job 4895564 checked strict coverage, expected theorem types, permitted axioms and all blueprint references at `3eadf84a1fb6`. Job 4895593 compared the fresh evidence and checked the publication records. The imports were corrected before the final run. Uniqueness is among all solutions of the original matrix tests. Existence here requires the real Lie action and the path hypotheses, which must be constructed on each group.

For #484 the quaternionic matrix calculation imports only the scalar coordinates verified in GJO1. GJGL1 checks seven theorems. Job 4895428 checked strict coverage, statement types, allowed axioms and the blueprint references at `1da6b803414e`. Job 4895431 compared the replay and checked the author records. These identities supply the matrix part of the Lie algebra comparison. The action on the smooth space still has to be differentiated.

For #471, GJY2 checks eleven theorems and one definition. GJY1 (job 4895200) had imported the later oscillator application. The underlying dependencies changed. After extracting the tangent map in GJO1, the proof uses only the real tangent comparison. Job 4895416 checked strict coverage, the expected theorem types, permitted axioms and twelve blueprint references at `dbd0c9371490`. Job 4895471 compared the fresh snapshot and the proof commits. An application to a smooth representation must still match the adapted columns and all path derivatives.

For #471 and #484 the native tangent matrix and quaternion coefficient formulas now live below their later applications. The declarations moved verbatim, with the original names and re-exports. The change of imports prompted fresh checks on both the extracted declarations and the selected original applications. Job 4895442 confirmed the identical blocks before the system Python rejected an option in the coverage tool. Job 4895448 ran strict coverage with the project interpreter. Job 4895509 checked both fresh results at `c348857ea38f`. Existing blueprint references remain valid. The move contributes no new proofs to the translation counts.

For #486, GJUN1 checks seven theorems and one definition. Job 4895429 checked strict coverage, the expected theorem types, allowed axioms and all eight blueprint references at `05dc3691eb68`. Job 4895466 compared the replay and verified authorship. The phase is retained on the original group. The infinitesimal calculation alone cannot decide genuineness or prove the packet classification.

For #477, GJZ2 checks five theorems and one definition. The initial replay GJZ1 (job 4895184) used an import of the later oscillator construction. Upstream changes to those dependencies prompted restricting the import to the defining projection and repeating the affected checks. Only the final evidence is indexed. Job 4895308 checked strict coverage, expected theorem types, permitted axioms and all six blueprint references at `0a67739e6589`. Job 4895337 compared the fresh result and checked the publishing commits. The identification of all derivatives still requires the real tangent calculation.

For #391 the admissible pair supplies a comparison with an actual Schrödinger pair. Its coordinate maps transport closure and duality. The projection out of the original open quotient gives multiplicity. Two occurrences with a common target give two nonzero joint maps, so source uniqueness and separation of representatives recover the source. The comparison of smooth objects for an arbitrary catalog remains explicit. The [proof credits](howe_authors.tsv) record the two translations checked in jobs 4894283 and 4894292 and the corrected source proof in jobs 4894364 and 4894387. The HWT2 proof of source uniqueness at a415bab138 depended on the former pair interface. HWK2 now uses the actual pair. The four fresh batches below checked 765 distinct declarations after changes to imports, proofs and the two local structures, with only the permitted axioms. On c6070bd4f5 job 4894748 built all 11,707 modules and audited 148,220 declarations. The reader found four references to retired names. After removing them and integrating the parallel library, job 4895075 on 3a97706858 built all 11,882 modules, audited 149,229 declarations and checked 5,985 tags in 595 chapters. The source comparisons for all four batches were unchanged. In the 131 theorem types and dependency searches, all 13 inspected paper Howe theorems and the pair comparison, graph and multiplicity have no local field path. The old conditional paper application still reaches 51 fields, including the category length input (#393). This does not discharge primitive ideal transfer or construct the paper models.

For #467, GJX1 checks 12 theorems and three definitions. Job 4895121 checked strict coverage, expected theorem types, allowed axioms and 15 blueprint references at `f72f0cfc2c7b`. Job 4895122 checked the fresh result and the publishing commits. The hypotheses on the coordinate map are explicit. This step alone does not construct the matrix differential on any of the ten groups.

For #456, GJU1 checks 12 theorems. In each signature the defining form and prescribed column form have the same symmetry. Their comparison uses a polynomial square root of a self-adjoint invertible operator, including in dimension zero. Job 4895055 checked strict coverage, all expected theorem types, allowed axioms and the 12 blueprint references at `2edc4a63b3df`. Job 4895069 checked the fresh result and publishing commits. Combined with #442 this removes the choice of an adapted basis. The passage from real velocities to an enveloping action is separate.

For #454, GJW1 verifies eight theorems and one definition. Job 4894976 checked strict coverage, expected theorem types, the allowed axioms and the nine blueprint references at `dd2be40b793c`. Job 4894982 checked the fresh result and publishing commits. The type A application extracts four fields from the smooth category, and the general existence theorem needs no enveloping action. The Lie bracket and complex extension are separate from this single-path calculation.

For #442, GJT1 and GJT2 check 15 theorems and five definitions. Conjugation by the full group imposes no determinant condition. Job 4894923 checked strict coverage, all 15 expected theorem types, axioms and the 20 blueprint references at `d1d69d70491b`. Job 4894946 compared the fresh replay and checked the publishing commits. The last theorem is conditional on a chosen adapted basis. Its existence for each signature is tracked in #456.

For #440, GJN1 checks 12 theorems and three definitions in the original signature and orbit conventions. In type C the odd partition size makes the adjustment by one exact. The metaplectic row uses the unshifted even size. Job 4894588 checked strict coverage, all theorem types, the axioms and the 15 blueprint references at `599eaf443d63`. Job 4894600 compared the fresh replay with that revision and verified the publishing commits. The identification of the half sum with the positive system is tracked in #449.

For #434, GJV1 and GJV2 check 21 theorems and two definitions. The alternating antidiagonal contributes a coefficient of two. There is no such entry for the symmetric form. Job 4894549 checked strict coverage, the 21 statement types, the axioms and the 23 blueprint references at `025cfb46fb92`. Job 4894551 compared both fresh results, recorded the replays and verified the proof authors.

For #413, GJR1 and GJR2 check 25 theorems and four definitions. The system uses nonzero matrix entries, the adjoint of the root vector and its actual bracket. The coroot has pairing two. The construction also applies to the empty positive set. Jobs 4894514 and 4894533 checked strict coverage, the 25 statements, axioms and 29 blueprint references at `820bea33d277`. Job 4894558 compared both fresh replays to this revision, checked the Git authors and recorded the results. The two builds span the removal of the old registration module. The compared source for each replay is unchanged.

For #416, GJL1 and GJL2 check 14 theorems and two definitions on the symmetric form in all dimensions and the alternating form in even dimension. At `5ca65b71e53e` job 4894275 checked strict coverage. The first review expression for `slot_difference_rev` bound its implicit size outside the universal quantifier. Job 4894304 made that binder explicit in the test and checked all 14 types, the scope axioms and the 16 blueprint references. The theorem and its kernel replay were unchanged. Job 4894290 compared the fresh results and checked the Git authors. The scalar calculation alone does not identify a positive system.

For #389, pull a source object back to the native cover and use both directions of the comparison on the target. The identity charts work for every normalized smooth tower pair. For a catalog, its two validity proofs select the covers, and the normalization comparison supplies the intertwiner. Four [translations](howe_authors.tsv) passed jobs 4893702 and 4893730. All 39 distinct declarations passed fresh kernel replay with only the permitted axioms. On d09222d6b0, job 4893952 audited 144,450 declarations in 10,997 modules and checked 5,606 tags in 571 chapters. None of its 26 theorem types or dependency paths requires `LocalAssumptions`. After #365 changed `LocalAssumptions`, HWN3 repeated the 26 affected declarations on dc003d7bb6, with no change to the pullback and model files in the other 13 checks. Job 4894131 examined the 17 affected theorem types and found no field paths. These checks do not construct an arbitrary atlas, identify primitive ideals or remove the registered pair fields from downstream callers. See #391 and #393.

For #381, the full group acts on the original enveloping algebra,
including the determinant-negative orthogonal component. GJF1–GJF3
cover 41 declarations. Job 4894062 at 6e91865f6328 checked all 35
expected theorem types, imported axioms and blueprint links. Job
4894068 checked the replay receipts and attribution. The greatest ideal
exists for every restriction of a full character. The comparison with
the cyclic presentation requires the stated kernel identification.

For #365, use the chosen upper coordinates of the raw simultaneous diagram. Apply ordinary scalar finiteness to every strict lower member in type C*. At size two the strict test list is empty and the endpoint uses the separate line argument. The [three translations](howe_authors.tsv) passed jobs 4893539 and 4893577. The first review was resumed on the corrected native declaration after an import failed before a verification receipt. HWS1 checks these arguments and their scalar dependencies. HWS2 checks the reduced lists and their callers after correcting the combined row, the arity of the character test functions and the last domain equality on the classical bridge. Job 4894018 on ed33aa89ab audited 144,411 declarations in 10,996 modules. The reader checked 5,605 tags in 571 chapters. Its separate check of 81 theorem types and field paths found no registered input in `actual_upper`, `actual_lower` or `actual_tests`. The specialization `raw_tests` still uses Duflo through the catalog. The original conditional Siegel conclusion still reaches 53 fields including forwarding, down from 54. The field count does not enumerate mathematical prerequisites. Both replay batches were fresh with only the permitted axioms. The real catalog comparison, category length, character and central transfer questions remain separate.

For #387, GJB1 and GJB2 cover the column representation, the trace
obstruction for solvable enlargements, the Borel and its diagonal
projection, the flag and the conditional equality of the cyclic left
ideals. Job 4894049 at 7faac80d24d7 checked all 26 prescribed theorem
types, the imported axioms and the 33 blueprint declarations. Job
4894064 checked both final snapshots and attribution. The positive
system and its half sum are identified in #413, #434 and #449.

The type A comparison in #358 uses the derivative on the same action.
GJS2 covers 16 theorems at c7c5f5101bc7. The earlier GJS1 snapshot was
superseded because seven imported sources changed on main, including
the removal of registered inputs. Only GJS2 supplies final evidence.
Job 4893955 checked all 16 expected types, the imported axioms and the
new blueprint references. Job 4894043 verified the source and proof
attribution. The subsequent smooth existence results are #535 and #561.

For #374 the comparison on [the given ambient oscillator](../src/chapters/good_integral_cw_subquotients.tex) is the identity on its space and uses `linear_op` on every operator, including the covering kernel. The two [reviewed translations](howe_authors.tsv) passed job 4893466. HWA1 isolates the matrix transport from a choice of appearing parameter. HWA2 follows it through the diagram and character applications. HWA3 repeats those 42 declarations because integrating #351 changed their dependencies. Job 4893741 on 5b8f3717a5 built and audited 144,444 declarations in 10,994 modules. The reader checked 5,604 tags in 571 chapters. Its type and field check on 39 theorems found no registered paths for the ambient assertions, `actual_howe` or `lower_tests`. The closed-image argument still invokes `characterIndependent` and `smoothFinite`. At this revision `raw_upper` uses Duflo, `raw_comparison` also uses character independence and the `raw_tests` wrapper still forwards the preliminary instances. Such forwarding is not a proof of their fields. See #365 for the oscillator tests and #391 for the catalog pairs. All listed replays were fresh with only the permitted kernel axioms.

For #351, [the selected row](../src/chapters/scoped_induction.tex) uses the preceding series, its compact cycle assignment and the unitary input twist. The scalar seed or the last registered step of the prefix supplies the assignment. Equality of entries transports the open quotient conclusion on the normalized first oscillator. The two [reviewed translations](howe_authors.tsv) were checked in job 4892939 and replayed in the project. HWJ1 lowered the native proof imports. HWJ2 checked the new statements and callers after removal of `jointHowe`. The two declarations in `Howe.RowSource` whose import closure changed after HWJ1 were replayed in HWJ3. This batch also rechecked the specialized history, the normalized descent results, and the high conditional applications. The joint proof and the cycle assignment have no path to a local theorem field. On the older conditional application, diagnostic 4893591 at ed193cec35 compared 40 roots with their printed types and axioms. `RegisteredRow.theory` reaches `primitive` and `przebinda`. `ModelRow.data` also reaches `characterAction`. `GoodSiegel.Data.theorem_2_1` now reaches 54 fields including forwarding, down from 55. The only removed path there ends at `jointHowe`. The arbitrary catalog, scalar tests, closure, bilinear and length inputs remain to be addressed separately.

The initial integration builds exposed a required `noncomputable` annotation and a compact-source name collision. HWJ4 checks the explicit compact pairings in the three affected modules. These modules are outside the 40-root diagnostic. Jobs 4892944, 4893090 and 4893587 and job 4893728 recorded the four batches. At bc57c243ec (tree `7c20fe86`), job 4893617 built all 10,993 modules, audited 144,440 declarations and checked 53,001 distinct blueprint references across 571 chapters. The paper result remains conditional. The standard kernel axioms do not discharge its mathematical hypotheses.

GJC1 and GJC2 cover 34 declarations in ten modules for #375. Job 4893649
checked the 29 theorem types, transitive axioms and all 34 blueprint
references on 11f29c138194. There are 18 Kimi proofs and 11 Codex
takeovers. A preliminary build of a GPT definition failed on implicit
matrix arguments. Verification resumed on the corrected definition with
the original translation candidates.

GJD1–GJD4 cover 77 declarations in 24 modules for #360. Job 4893626
checked the 67 theorem statements, transitive axioms and 77 blueprint
references on d02f732b7b92. The original 57 Kimi proofs and 10 Codex
takeovers are recorded separately. Job 4893604 found no changes in
the import closures of the first three batches after integration.

GJM1–GJM11 and GJM14–GJM15 cover 188 declarations in 51 modules
of the JAMS (2.1) comparison (#333 and #345). Job 4893412 checked the
162 theorem types against their statements, the transitive axiom audit
and all 188 blueprint references on 1b6a2ea9e1cd. The 142 Kimi proofs
and 20 Codex takeovers are attributed to the original commits.

The table counts only the retained declarations. A module name also used
by #340 was changed to JAMSAdjointGenerators. GJM14 covers its affected
imports and the final applications. After the upstream merge GJM15 covers
eight more modules with changed dependencies. The remaining import closures
were compared byte for byte. GJM12 is superseded in full. GJM13 was
withdrawn before it started. The four central character statements feed the
ideal and differential comparisons proved in #313.

For #315, [source recovery](../src/chapters/good_packet.tex) on
the normalized smooth tower uses the actual source direction of duality.
Comparing the determinant permutation and the selected row removes the
choice of oscillator, including the empty diagram. The two row hypotheses
of JAMS 5.1 for one fixed choice suffice to separate its ordinary labels
from those for any other choice. The quaternionic argument uses the
weak diagram and the full signed fibre. Exhaustion compares the two
cardinalities on the same finite packet. None of these results establishes
nonvanishing at a specified level or the cycle or count hypotheses.

HWD1 and HWD2 are the eight independent replays before the change in #334.
The declaration and field audit in job 4892846 found no registered inputs
on these eight results. The [proof credits](howe_authors.tsv) record seven
Kimi proofs and the Codex correction of the final definitional equality in
`parameter_independent`. Formal Geyser jobs 4892990, 4893067 and 4892761
checked the translations. The first verification of HWD1 ran out of time.
After the import changes, HWD3 rechecked both modules at c5dc374c74.
The eight statement hashes and axiom lists are unchanged. Jobs 4892740,
4892820 and 4893344 checked the recorded rows. At this integration revision
job 4893173 built all 10,937 modules, audited 144,169 declarations and
checked 52,850 distinct Lean references in 571 blueprint chapters.

At cb63e1ff79, HWT1–HWT3 cover the [tower migration](../src/chapters/good_coinvariant.tex)
in #334. The tower is the actual Hausdorff quotient of the given models.
Source separation uses the bilinear theorem on the specified pair and
separation of its source representatives. Closure follows from the quotient
construction. The smooth block uses a series in its original category.
The [proof credits](howe_authors.tsv) identify the three translations of
these arguments. Jobs 4892504 and 4892514 generated and checked those
proofs. Jobs 4892740 and 4893109 recorded the three independent batches.
The new inputs and the change to the shared class required replay.
`MixedParameter.extended` was requested as an instance and checked as a theorem.

The fresh receipts match the import closures at 8fbcf85be8.
Job 4893072 built all 10,873 modules, audited 143,768 declarations and
checked 52,582 blueprint references in 569 chapters after merging the
upstream repair of the duplicate chart label found in job 4892675.
Jobs 4892846 and 4893077 compared the field paths. The abstract
`Recursion.injective`, `TowerPlan.presents` and `GoodPacket.realized`
now have no path to a registered field. The explicit graph and closure
hypotheses remain. The older `GoodSiegel.Data.theorem_2_1` reached 55
fields after this change, down from 59. This includes forwarded fields.
It is a conditional result. Neither these paths nor the axiom audit
construct the catalog or prove its other inputs.

At 92b70acf65f0, GZ01b through GZ09 cover the [traceless comparison](../src/chapters/analytic_special.tex).
There are 171 theorem bodies and 23 definitions across 31 modules. Job
4892920 matched all nine fresh receipts to the integration checkout and
audited the authors and proof digests. The earlier GZ01 stopped at an
inherited norm instance. GZ01b specifies its type. Job 4892911 at f987fa83918a
checked the 171 independently supplied propositions and all 6,012 declarations
in the 210-module import closure against the three permitted axioms.
Its reader then found a cycle among the existing annihilator tags. The
upstream merge resolved it without changing the import closure. Job 4892971
checked those input bytes again, the 194 references in the new chapter and
the global dependency graph. All 10,749 library modules were reachable in
the static coverage plan. That plan covers imports only.

The [author ledger](translation_authors.tsv) records 150 Kimi proofs
(844 nonblank proof lines) and 21 Codex takeovers (106 lines) for the
special series. The original commit identifiers and the literal proof
hashes are preserved. These counts concern the 171 checked bodies.

At 40c060faaf, JAM1–JAM3 check the [independent statement](../src/chapters/main_theorem.tex)
of JAMS Theorem 2.1. All four modules had fresh kernel replays and all
40 declarations use at most `propext`, `Classical.choice` and `Quot.sound`.
Job 4892137 checked that the import closure contains none of `LocalData`,
`LocalAssumptions`, the packet row or the representative table. It printed the
full group, action and orbit binders and checked the explicit invariant form.
Its separate check of the unfinished proof reported three holes and confirmed
`sorryAx` in that proof. No draft appears in the replay ledger.

GA1b through GA7 cover 100 theorems, 15 definitions and two structural
types. The scoped reader and axiom audit at 19a6186c2e checked the new
chapter against all 117 declarations and its import closure. These
deductions have no registered input. They quantify over a finite-dimensional
complex Lie algebra, a compatible adjoint action and exponential chart,
generating principal grading spaces and triples on the specified orbits.
The principal automorphism result requires exponential compatibility and
preservation of the principal orbit. Applying this to all holomorphic
automorphisms still requires the corresponding realization.

At 0a79d17b7eb9, job 4887269 checked 251 original propositions against
their published theorem names, the four analytic chapters (389 linked
declarations) and the axiom audit in the 141-module import closure.
Job 4887270 matched all input paths and bytes for the first 18 GX
batches (272 targets) to their publication checkout with fresh receipts.
These checks cover the indicated imports.

At eac06dea2157, job 4888176 checked all 394 original propositions
against the published theorems through GX27, the eight analytic chapters
(540 linked declarations) and the axiom audit of the 191-module closure
(5316 declarations, including 4066 theorems). Job 4888175 compared all
33 fresh batches (423 targets) to that checkout with no source changes.
The expanded unit and matrix import graph required a joint check.
The checks are restricted to these imports.

At f4b823ed63e7, job 4888678 checked every one of the 400 original
propositions against its published theorem, including the final corner
and quotient chain. The reader checked 546 declarations and 66 tags in
eight analytic chapters. The axiom audit covered the 195 imported
modules (5323 declarations, including 4073 theorems). Job 4888677
compared all 37 fresh batches (429 targets) with no source changes.
The final chain changes the import roots. Job 4888679 matched the 101
new analytic modules to the reviewed sources and found all 9604 library
modules reachable in the static import graph for that revision.
The library-wide check only concerns import coverage.

The GX batches record 400 further theorems and 29 definitions.
Each revision contains the exact replayed modules. The verification
used private snapshots so that publication could separate proof bodies
by author. The [translation ledger](translation_authors.tsv) links each
proof to its publishing commit and digest. The first 100 entries preserve
their original Git history.

The comparison for Counting 2.5 uses compatible exponentials and
explicit hypotheses on the principal orbit. The complete normed
algebra model has an exponential chart. In finite dimension the unit
group is path connected and its adjoint action has the required
exponential identity. The full general linear group has a specified
grading and scalar reference, so its invariance test needs no orbit
uniqueness hypothesis. The string calculation below supplies the principal
orbit and completion results in the full matrix case. The construction
on arbitrary reductive subgroups remains open.

The corner comparison proves the neutral square identity without
assuming the adjoint representation is faithful. In the full matrix
algebra the two scalar signs are the only possible central involutions.
A discrete central subgroup containing the negative identity kills both
signs and the reference value. Hence the analytic orbit predicate in
the quotient agrees with evenness for the original action.

The first GY batches cover 365 theorems and 37 definitions in 60
modules on intrinsic Jordan strings, the dimension comparison, the
general linear group and product coordinates. Each of the 20 receipts
was compared with the merged sources at a852b0329f91 in job 4891045.
The source comparisons were empty. Jobs 4890112, 4890739 and 4890995
checked the original 266, 70 and 29 theorem types against the final
declarations. The first job used files matching 7317c569, including
the boundary module added while it was queued. The attribution ledger
tracks the reviewed proof bodies separately from the statements.
Job 4891231 matched the Git authors and proof texts. At 2d76fa996ebb
job 4891239 found all 10094 library modules reachable. Job 4891357
rebuilt the analytic import closure and audited its 6450 declarations
including 5040 theorems across 289 modules. It checked the complete
blueprint tag graph, proof markers and 948 distinct Lean references
in the analytic chapters. Declaration checks were restricted to this
closure. Fresh kernel replay covers the targets in the receipts.
The upstream reader changed before publication. At 8ed51f4c5706
job 4891458 matched all 291 input files and found 10245 reachable
library modules with none missing. Job 4891459 checked the same
analytic closure with the amended reader and all 5321 tags across
559 chapters. It resolved all 948 analytic declarations.
All checks allow only the standard axioms. The results introduce no
registered inputs. The comparison of the full reductive group and the
general realization problem in [#20](https://github.com/jiajunma/unipotentrepn/issues/20)
remain open.

The last six GY batches cover 135 theorems and two definitions in 28
modules. The original theorem types were checked in jobs 4891247,
4891447, 4891586 and 4891636 with 67, 35, 25 and 8 targets respectively.
Jobs 4891642 and 4891663 compared the fresh kernel receipts against the
integrated sources at ecd3ed970817. There were no source differences or
replay cache hits. These results use only standard axioms and introduce
no registered inputs. The two GY series together account for 500 new
theorems and 39 definitions. At 1f2851cafd1d job 4891678 found all
10299 modules reachable and matched all 88 new module hashes.
Job 4891679 rebuilt the analytic closure and audited 6596 declarations
including 5184 theorems across 317 modules. The scoped reader checked
all 5348 tags and the proof markers in 561 chapters. It resolved all
1085 distinct Lean references in the analytic chapters. This scope
covers the imported analytic modules and the 539 new declarations.

The [translation ledger](translation_authors.tsv)
attributes the final proof bodies separately from the mathematical
arguments and the theorem statements.
Job 4891680 matched all 1000 proof bodies to their published
snapshots and 57 sets of kernel receipts. The first 100 use historical
attribution. The next 900 also have separate author identities and
client trailers in the commits introducing them.

The comparison uses all finite tuples of full complex matrix groups,
including the empty tuple and zero sizes. The action on a discrete
central quotient is induced by conjugation and retains the original
Lie algebra. For any nilpotent tuple the sign intersection determines
which even orbits are analytically even. The general problem in
[#20](https://github.com/jiajunma/unipotentrepn/issues/20) remains open.

Each row names a Git revision containing the verified inputs and an independent
replay with no replay cache hits. R103 and R111 used frozen inputs matched to the
listed checkout. The table counts inspections, including definitions, inductive
types and instances. The declaration ledger preserves the requested kind, actual
kind, statement specification, projection owner, type hash and axioms.

| Batch | Revision | Modules | Targets | Scope |
|---|---|---:|---:|---|
| GA1b | 05d9d4935b | 3 | 18 | Adjoint action, triples and weight strings. Corrected the scalar form of the bracket in the action before the successful check. |
| GA2b | c7c7c4c9f8 | 3 | 26 | Positive spaces, the scalar exponential and the group predicates. Replaced an inapplicable field notation before the successful check. |
| GA3 | 6158c3b0c4 | 2 | 16 | Integral weights, local exponential charts, generation and transport of weights. |
| GA4 | e24fcdb498 | 3 | 18 | Highest-weight induction, disjointness, positive contraction and orbit transport. |
| GA5 | b3987af1ea | 4 | 12 | Semisimplicity, positive highest weights, principal root generators and orbit predicates. |
| GA6 | 202e0d5a93 | 2 | 17 | Centrality, the obstruction, convergence and the faithful converse in Counting 2.5. |
| GA7 | 19a6186c2e | 4 | 10 | Independence of both triples and compatible automorphisms. The two structural types in Data are new inductive targets. GA2b checked only the six definitions there. |
| GX0 | fbe55109ebf4 | 1 | 5 | Exponential comparison data. Fresh job 4885707, request 5d1d5db46c1f42f3bbb8e2ab4d955bb4. |
| GXQ | 5b5f5112fd42 | 1 | 4 | Central quotient data. Fresh job 4885775, request ed1843d82642448fb88d37e99d6b6712. |
| GX1 | 25ee3a15cac3 | 3 | 24 | Exponential lines, lie images and periods. Fresh job 4885830, request b4d3c7a1e32449efa758abfdc03fcbf2. |
| GX2 | eeb3b365a7af | 4 | 28 | Central periods and graded images. Fresh job 4886036, request 805c98841a21416cbac9b57ffe71ec39. |
| GX3 | c63f7eb93ce2 | 2 | 9 | Defect lattices and quotient charts. Fresh job 4886036, request 7cfc0e8bdbb8432a90ac5cdd6963475a. |
| GX4 | c138a9fafa08 | 5 | 32 | Adjoint lines, triples and equivalences. Fresh job 4886036, request 4b5e7407fce140e1a90445acffca62b1. |
| GXUb | e42ac381c60e | 1 | 5 | The complex algebra unit model. Fresh job 4886036, request c6132eada41f4229a2d153dca7779528. |
| GX5 | 343ba9fb415c | 1 | 4 | Differentials of comparison maps. Fresh job 4886224, request 8a0d07d8fbdb44ea893fca80be651e25. |
| GXW | 58f4c5d36fab | 1 | 2 | Principal witnesses. Fresh job 4886224, request 9ad02c651db540a394c1333a67e6f1b2. |
| GX6 | 102387e24347 | 4 | 30 | Images, centers and defect tests. Fresh job 4886316, request efdcfc693f64484590af78e3a4f995e7. |
| GX7 | b4259fbc41e5 | 4 | 28 | Central quotients and towers. Fresh job 4886316, request 88742b24897a4c4a9a21e81f0557920a. |
| GX8 | 21dfd0ad093d | 6 | 34 | Unit geometry and central descent. Fresh job 4886460, request 7d1d0b021ab643f08572f3eefb117d7c. |
| GX9 | 1b6c7f6244e0 | 1 | 2 | Integral orbit transport. Fresh job 4886460, request d40719474bb540f09d20b77773acd5e7. |
| GX10 | 819528e29957 | 4 | 25 | Derivatives, orbits and unit periods. Fresh job 4886710, request c6b7c7dc956e430aac63f8a5c7424522. |
| GX11 | 71bcf2c3f2be | 2 | 7 | Unit charts and regular spectra. Fresh job 4886934, request 50ded5c8ae984b868ec4746ca6061686. |
| GX12 | 2d73f7c067e4 | 3 | 9 | Principal and represented orbit comparisons. Fresh job 4886934, request 2976a9ce59f14a67a499964d93db5cca. |
| GX13 | 569da7129e93 | 2 | 11 | Unit curves and the regular module. Fresh job 4886934, request 0a6cb2fe28bb4406ae533a0bb1ef6b2c. |
| GX14 | 6bc0e274228c | 2 | 13 | Scalar periods and algebra transport. Fresh job 4886934, request aecbe71c56a7417a80b4f30d0363b7be. |
| GXM | 321859dfaebf | 1 | 3 | The standard matrix grading. Fresh job 4886866, request 88988fd6cfd14904ba6200246c96749c. |
| GXM1 | f55180f73598 | 2 | 8 | Matrix weights and phases. Fresh job 4886934, request 3ac8ed84356744d7860db4c322b8355b. |
| GX15 | 3169b83e54de | 3 | 10 | Diagonal signs, exceptional parameters and operator exponentials. Fresh job 4887172, request 27119a1940ef4319be818f9d4b3acc21. |
| GX16 | 6ab6df721ab4 | 4 | 17 | Regular actions, derivatives and the adjacent matrix weights. Fresh job 4887287, request 067c7706095c4c1fa5a67da116597eb9. |
| GX17 | cacb089167e7 | 6 | 15 | Unit group data and elementary matrix generation. Fresh job 4887453, request dd486c1be3ba47ff94d19bd2cc4eeac3. |
| GX18 | 205b4312fd06 | 6 | 26 | Algebra equations, unit germs and matrix signs. Fresh job 4887560, request d48821fcd2a14a8ab540bb41c32af74f. |
| GX19 | 105b05b2a351 | 4 | 13 | Derivatives, reference detection and the standard grading. Fresh job 4887560, request 6424231d98d3422e999164b49a00a64c. |
| GX20 | 258f0e5bd862 | 3 | 8 | Logarithmic coordinates, diagonal phases and the corner map. Fresh job 4887560, request de1fe6869e3c4dcd9e4ab51634cc8db1. |
| GX21 | a474b8bc9617 | 5 | 12 | Transport of neutral values and exponential comparison. Fresh job 4887560, request 2f492f996d74425cb47568bd4e4dec6b. |
| GX22 | bfa1c3866ab8 | 5 | 14 | Unit kernels, bracket preservation and the standard lattices. Fresh job 4887786, request 8cda82c33ade462fa8d5363d3be00758. |
| GX23 | 7a68253d30c4 | 2 | 3 | Differentials as lie maps and the corner inclusion. Fresh job 4887786, request 38c53624cbd14822b8625d097c26a9b8. |
| GX24 | 908c6ef37095 | 5 | 10 | Principal stabilizers, matrix completeness and unit automorphisms. Fresh job 4887953, request 9870789afa2642f68e2b6fcf387c5836. |
| GX25 | 1d13fb12cc9f | 1 | 4 | Natural signs under matrix symmetries. Fresh job 4887953, request f2bfd914ac54448d96fb2399694fd290. |
| GX26 | a51e3785a9d4 | 1 | 2 | The local logarithm at one and germ rigidity. Fresh job 4887953, request 808fb6e4db0b43a6b8ba6fd4beaf9bf5. |
| GX27 | 6be07e187867 | 2 | 6 | Exponential germs, inverse differentials and matrix orbit invariance. Fresh job 4888090, request a6b84f02821248fcaa07b51b502c9bb5. |
| GX28 | 8bf0c7a93593 | 1 | 2 | Diagonal exponentials and the central square argument. Fresh job 4888208, request 9d98d7d55916400aa802d38e89cfe78e. |
| GX29 | 972aa0d121c9 | 1 | 1 | The neutral involution in an algebra of units. Fresh job 4888290, request ec7818728d3b4f4e8506adc835d7d51a. |
| GX30 | 080d1ab7545a | 1 | 1 | The two possible central matrix signs. Fresh job 4888551, request eb34dcb6be3b4d74914a13bb939c2d01. |
| GX31 | a46422f4570d | 1 | 2 | Evenness and represented orbits after killing the signs. Fresh job 4888597, request 6c7fdf1077ce438bb982f5ed8248dbb8. |
| GYA | 78a9cdf3ca97 | 1 | 8 | String coordinates, shifts and synthesis. Fresh job 4888972, request ac924276c26c4ee994998f153a2994f6. |
| GY1 | d7627b778bac | 2 | 17 | Slot expansions and the three brackets. Fresh job 4889262, request 9eae09a76d1e4562b8fbdf46528f2b53. |
| GY2 | 287b6078eb82 | 4 | 33 | Column sums, restriction to heads and operator comparison. Fresh job 4889368, request 0cfdc3b1adcf4fc28566a34efc8267da. |
| GY3 | 60a28bf54911 | 3 | 27 | Width bounds, the cyclic shift and the matrix action. Fresh job 4889368, request 5d8566752f8a471ebdc29343e5fddb6b. |
| GY4 | e932e71dd165 | 3 | 29 | Intrinsic head dimensions and the principal matrices. Fresh job 4889505, request e4835c8da469421d8f7727425da9b66e. |
| GYBH | 70fecc6620a2 | 1 | 1 | Linear equivalence defined by restriction to heads. Fresh job 4889855, request 20ddf117608749cc88c6896b96ede9d1. |
| GYBV | 03b49268b5ed | 1 | 3 | Head values, evaluation and extension. Fresh job 4889368, request 6f972feac86b42949880b5a7c13c0fac. |
| GYCM | 5f42c8f7668d | 1 | 3 | Raising and lowering matrices and power ranks. Fresh job 4889153, request 470a31f3414f438faee0a1233ee55546. |
| GYD | 08bdbfeeefa9 | 1 | 4 | Orbit closure, rank bounds and regularity. Fresh job 4889505, request 09668062ab514164bc761b0e59ac3d81. |
| GYE | 4d111ca32979 | 1 | 4 | Row multiplicity and scalar signs. Fresh job 4889668, request 37af7ceba1dd46fe82a98d94a940b84b. |
| GY5 | 638ed4451259 | 4 | 36 | Lifts, rank order, profiles and changes of basis. Fresh job 4889584, request ad27fc94ffe247a3a000cd7189d05312. |
| GY6 | 02c61d512568 | 2 | 10 | Synthesis and the transported grading. Fresh job 4889668, request b40257e8fdba4d628000e95f0bb2f807. |
| GY7 | c2d25c66431e | 2 | 10 | Equality in the square sum and the sign slices. Fresh job 4889855, request 532b903e5558407eb63341d4275e2a08. |
| GY8 | 658e6b5c6e69 | 6 | 46 | Completion, interpolation, specialization and the matrix reference. Fresh job 4889855, request cfa24c4ff3914a9f9b23aec9408dadc7. |
| GY9 | c0610c85bec5 | 3 | 27 | Intertwiner dimension, simultaneous grading and sign counts. Fresh job 4889989, request 0929f1f498c641f9ba5f599860e52c36. |
| GY10 | 79fb7e1ea7ff | 8 | 27 | Head separation, uniqueness of extension, finite rank tests and matrix conjugacy. Fresh job 4890085, request 4e9c1f92e2fb43ed96451b36d876401b. |
| GY11 | 320603c26ba5 | 3 | 27 | Strictness on the boundary and eigenspaces of the row sign. Fresh job 4890215, request 3fddbe9ef7e14237a32dfd0d20e96b04. |
| GY12 | 661bf2045b8d | 7 | 48 | Minimality, openness, parity, sign coordinates and the product model. Fresh job 4890636, request 146805d3f3cd4c84a117666f167c6575. |
| GY13 | f38e9df77b4e | 6 | 37 | Matrix fixed spaces, principal orbits, sign multiplicities and product coordinates. Fresh job 4890927, request 6a5ad26e04da4e4da746b691e1ab22ae. |
| GYFS | 1bce48130ace | 1 | 5 | Reference families, independent signs and evaluation. Fresh job 4890804, request f0cb64da69df4c9d8524bc470c788f29. |
| GY14 | 928f78fd9957 | 5 | 37 | Unit orbit comparison, tuples of triples, centralizers and coordinate exponentials. Fresh job 4891047, request 82003f0b4677434d8b41c8a4ad0be8dd. |
| GYFG | 7f9f8f005084 | 2 | 8 | Matrix quotients and the two sign kernels. Fresh job 4891197, request 1fd0c44bdece4ec3a0e8c0fa254a980b. |
| GY15 | 95187c296801 | 4 | 24 | Minimum orbit, adjoint weights, generation and the two sign subgroups. Fresh job 4891246, request 9a01d38706fb4a6ebb6ded2c0e841dfc. |
| GY16 | ee62fc83a7dc | 8 | 35 | Principal references, GL parity, product witnesses, the center and discreteness. Fresh job 4891446, request adc86c2e9f204b11b686e351ae71f3d0. |
| GY17 | 30d25d621355 | 8 | 25 | Coordinate transport, generation, analytic periods and the product quotient criterion. Fresh job 4891585, request fbb896aeaf1a4bfe8e8fff69bd4f9676. |
| GY18 | 584f5aa07138 | 1 | 8 | Finite tests, dependence on the intersection with signs and concrete kernels. Fresh job 4891635, request 314d83b91b644427a9bf4464b37e24d4. |
| GZ01b | e45d6e5c459d | 1 | 5 | The inherited traceless Lie algebra, inclusion, scalar part and projection. Fresh job 4892021, request d8f7c04e522845059c2fa1bcdbae4e22. |
| GZ02 | d49329322846 | 4 | 18 | Determinant tangent terms, conjugation, row normalization and trace constraints. Fresh job 4892108, request f8e55d83cc204839b066d96e9d3baf07. |
| GZ03 | 63451ad96ea7 | 5 | 38 | Center, coordinates, scaling, projection and row identities. Fresh job 4892213, request 775f0a7e9e674fa2a1b3d09ba5b7e297. |
| GZ04 | 77562806c198 | 5 | 33 | Adjoint series, completion, inclusion, standard triples and splitting. Fresh job 4892283, request 29d553e91fa549d68929ceaf23b6a7c4. |
| GZ05 | 50b7cc89a310 | 5 | 31 | Restricted conjugation, weights, row units and topology. Fresh job 4892283, request 4882116efaf44569b8080be930473515. |
| GZ06 | eb1769a63b88 | 5 | 31 | Determinant differential, Lie centralizers and direct sum comparisons. Fresh job 4892397, request 341608ec9eb34d3cb10311fc6be6bb4e. |
| GZ07 | 45f68e12d1aa | 3 | 28 | Exponential character, intertwining and connectivity. Fresh job 4892505, request 32efc0bbcb1b43169e9cf073569a4af5. |
| GZ08 | 9ae44a74a3e1 | 2 | 8 | Adjoint exponential and principal projection. Fresh job 4892680, request 91ff6571fd5f40c59fbc70de2c7b0061. |
| GZ09 | 8cfd8979e5d9 | 1 | 2 | The global and local determinant-one criteria. Fresh job 4892879, request cbff8f1afa4d4f9a8081a6f71c52cc1b. |
| GJM1 | e6d421d30dc1 | 1 | 1 | Finite-dimensional scalar curves in the enveloping algebra. Fresh job 4892493, request 4539a482463440f3b8521055f34eb7a8. |
| GJM2 | 4b993796a5d5 | 1 | 2 | The determinant cover and its projection data. Fresh job 4892519, request 3b093d9d49bc45bfbd82349e4be1fe15. |
| GJM3 | 691518bb067f | 3 | 16 | Matrix isometries, their group law and surjectivity of the cover projection. Fresh job 4892606, request 59c18608f3554b75a0272b19e4d0e6b1. |
| GJM4 | 91ded23a33d2 | 1 | 2 | The matrix-to-endomorphism coordinates in type A. Fresh job 4892687, request 232c822374dc4b80acbb9be52535a5d6. |
| GJM5 | 60266ed78e67 | 5 | 23 | The group action, matrix exponential and product rule on scalar curves. Fresh job 4892701, request acdd2870ebc64c35a789e9d406a9b3f1. |
| GJM6 | 4b2475beafa3 | 5 | 12 | One-parameter action, dual separation and matrix columns. Fresh job 4892755, request e4d993c631d342eabde40e5b7fa4c39e. |
| GJM7 | 693680afdd3f | 5 | 17 | Image on Lie generators, determinant fibres and root counts. Fresh job 4892798, request 8b53c802b08247c1920a37d01342a079. |
| GJM8 | 79f44a2dcb87 | 3 | 10 | The exponential lines and the type A Lie and algebra equivalences. Fresh job 4892839, request 36be45cf48f74da8bc997a02f3c72f83. |
| GJM9 | d5f857877cdd | 5 | 18 | A determinant-negative isometry, projected coordinates and cyclic central characters. Fresh job 4892892, request 78547b1a1eb24ba0b42792ab1dd21a6e. |
| GJM10 | 71c20f100ee9 | 1 | 4 | Translation of the exponential orbit. Fresh job 4892966, request fe7efc9150e1486999d676b534719335. |
| GJM11 | 6053f057fe33 | 2 | 10 | Descent of cyclic relations and half-neutral strings. Fresh job 4893021, request 601c5496f8e14bb98ac07f16d453f867. |
| GJM14 | f966a64652f0 | 11 | 45 | Renamed adjoint generators, fixed center and kernel, determinant cover and four type A character applications. Fresh job 4893280, request 03d925ab826e492d8f705771636a7c46. |
| GJM15 | 1b6a2ea9e1cd | 8 | 28 | Cartan coordinates, rho, Verma presentations, the full type A character and its Weyl orbit after dependency changes. Fresh job 4893280, request d5265cb1cbd947129437b0a29cf40d7f. |
| GJD1 | 4c782a6c528c | 4 | 14 | Directions, the real exponential and separation by scalar derivatives. Fresh job 4893093, request cccc8e02361641ebad5bdb5a47a67279. |
| GJD2 | 12ff75043b6e | 3 | 8 | Differentials on the generated Lie algebra and real exponential paths. Fresh job 4893228, request 5a982dbb0808471f898ed7e540bc8d0a. |
| GJD3 | f8b0c3ca015e | 8 | 32 | Complex columns, quaternionic blocks, the signature form and the lifted phase. Fresh job 4893410, request 67ec945ce57644258994a501bf1c4c1f. |
| GJD4 | 1588b4295f02 | 9 | 23 | Spanning and uniqueness on the two linear and the two unitary groups. Fresh job 4893616, request f5cf25f1922647b9aea9e669512e2b9a. |
| GJC1 | 1c79a7c2da76 | 9 | 30 | Matrix reductivity, reflection equations and separation on the diagonal. Fresh job 4893633, request 10c882d13f2049948427afae812a0a29. |
| GJC2 | 60be425c8994 | 1 | 4 | The regular centralizer, the Cartan property and the diagonal projection. Fresh job 4893641, request 0e506fa3637f4d828a5f3fc5e3d4b8bd. |
| GJS2 | c7c5f5101bc7 | 4 | 16 | The full-center maximal ideal, the stable annihilator and both tests on the four type A actions. Fresh job 4893953, request b7215b378f0f42cea098959c8dcc5567. |
| GJB1 | cdb6fdbec492 | 11 | 32 | The matrix Borel, its projection, the actual flag and the ranges of its defining relations. Fresh job 4894003, request 9fb29d89629e4cdd8ebc6e859f8556f9. |
| GJB2 | 667e0b2982d8 | 1 | 1 | Equality of the left ideals under the stated diagonal shift formula. Fresh job 4894042, request 96c68726f1ff4e91bfe9c453e8543819. |
| GJF1 | 0db377c5e349 | 10 | 24 | Finite-dimensional sources for conjugation, orthogonal lifting and the stable part. Fresh job 4893931, request 0cfb5185180246ba8c30873a364126db. |
| GJF2 | 12cc590329e0 | 6 | 14 | Properness of the sum, the greatest stable ideal and the cyclic kernel on the given algebra. Fresh job 4894034, request 3658d924f73d43f4afc325035acff89c. |
| GJF3 | 749215bb5e94 | 1 | 3 | Both directions of (2.2) for the stable part of the original annihilator. Fresh job 4894053, request 667c229042654062be07717d3dbf6281. |
| GJL1 | 0b23ecb6419e | 4 | 14 | Canonical intervals, reflection, the two endpoint conventions and individual row coefficients. Fresh job 4894210, request e011148acd534fdfb96d78404f8e66fa. |
| GJL2 | ac70f51f7025 | 2 | 2 | Summation over the finite pairs and the two terms of the highest weight on the original matrix. Fresh job 4894271, request 82550a7dc1b44b3790b9e34982251cfc. |
| GJR1 | fcdf74f38ce6 | 5 | 17 | Weights from matrix support, opposite vectors, the diagonal bracket and nonzero pairing by trace. Fresh job 4894237, request b6b368e7378b4b96aebfb8668f48c9f7. |
| GJR2 | 820bea33d277 | 6 | 12 | Positivity on the upper triangular flag, finiteness, normalized opposite pairs and the complete matrix root data. Fresh job 4894532, request b42ae9a5baa240d7a27463dbf4a93c75. |
| GJV1 | bf224f02b98d | 8 | 22 | Reflected units, the two endpoint conventions, canonical representatives and the diagonal tests. Fresh job 4894456, request 045807dc44524d3c9fc0b611781477d7. |
| GJV2 | 64dd353c6735 | 1 | 1 | Injectivity of the weight on the set of canonical pairs. Fresh job 4894534, request e3a8fc31acec4be392c65cb823a7246e. |
| GJN1 | 20bd7e4093c6 | 6 | 15 | The neutral functional, realization of arbitrary leading coordinates, uniqueness of the doubled list, actual form and rank, and weight on each of the six signatures. Fresh job 4894569, request 5dac731fc37448e3acfd5d525d4e3f77. |
| GJT1 | 76210b2cf557 | 7 | 19 | Change of column and Gram coordinates, transport of path derivatives, full stable annihilation and change of the differentiating witness. Fresh job 4894827, request ab11a77045cd4683a05573b0ba7941c5. |
| GJT2 | 14868917a5db | 1 | 1 | Equivalence of the original six special action predicates with their tests in any fixed adapted basis. Fresh job 4894912, request eab4241ca8374fddaaa00378436387f8. |
| GJW1 | 5d158734d0f8 | 4 | 9 | Existence and uniqueness of the continuous operator for each path, comparison on generators, transformation laws and both category applications. Fresh job 4894967, request f7f7e9c6fe1a401db5e633b86be0f183. |
| GJU1 | 91c4c35091b0 | 7 | 12 | The ratio of two forms, self-adjoint polynomial correction, defining dimension, prescribed symmetry and existence of adapted bases on all six native groups. Fresh job 4895025, request 714c8f5dfb1447ae828a089c5ec1439a. |
| GJX1 | 2514b95907be | 6 | 15 | The pair identities, the complex Lie extension and the existence and uniqueness of an enveloping action agreeing with all real generators. Fresh job 4895086, request 505779fe22cd47f9a96d4458f9343da4. |
| GJZ2 | 0a67739e6589 | 4 | 6 | Defining matrix equality and both directions of the infinitesimal isometry test on the actual defining space. Fresh job 4895309, request 420677e7512f48d8b4e394ba7d0a20f6. |
| GJUN1 | 05f73c7b8478 | 3 | 8 | The signature projection, the finite kernel, skew real coordinates and lifted exponentials for both choices of the cover. Fresh job 4895418, request 8a14ce04a30240e0aa78dd9b8389bfa1. |
| GJO1 | c348857ea38f | 2 | 5 | The native tangent map and two quaternion coefficients with their product formulas. Fresh job 4895326, request fa488285751b41c080c3e99b84c973fd. |
| GJO2 | c348857ea38f | 4 | 7 | The original oscillator generators, their realization and the quaternionic left action through the original imports. Fresh job 4895412, request 09990b7195be44f9aceed7cef4bd0ceb. |
| GJY2 | dbd0c9371490 | 4 | 12 | The actual polar matrix tangent algebra and unique complex coordinates on the native infinitesimal isometries. Fresh job 4895415, request 4fd2277dc49e4023879a35e700662c7c. |
| GJGL1 | 64cba6477b78 | 3 | 7 | The real and quaternionic products and both real coordinate bijections, in the exact column convention. Fresh job 4895414, request f1712269948343a9a401fe14de746a6a. |
| GJTR1 | ad01b6016197 | 4 | 5 | Real path velocities in all matrix entries, spanning and a unique enveloping differential from the real Lie action. Fresh job 4895553, request 26fb1b88d1c74582929f2115b56a7386. |
| GJH1 | 0c96b2b7f92f | 7 | 13 | Characterization and realization of all real matrix velocities, closure under conjugation and brackets, and the derivative inside the submodule. Fresh job 4895545, request a11ba66745f54dc09338d364e43420a2. |
| GJWA1 | 96e4e4cac10d | 3 | 7 | Real-linear dependence on the actual matrix velocity from continuous scalar path operators and the finite-kernel chart. Fresh job 4895745, request 9a50ef5ba8ba4039905dabaccab54a89. |
| GJNA1 | 288d4f2d5897 | 4 | 10 | The pair bijection, real Lie laws, path velocities and native real action of each smooth moderate representation in adapted coordinates. Fresh job 4895773, request 983e061233e949d7bf3a5782192c6895. |
| GJMT1 | ab7ada68654f | 5 | 16 | The diagonal of the neutral strings, its permutation in the metaplectic row and the half-trace of its half against every Cartan element. Fresh job 4895854, request 7a4bdab05a374174b3fc9c7969fc4e3c. |
| GJTA1 | e99f8c0bcbfe | 6 | 15 | The Lie map, real and quaternionic unit projections and lifted paths, and both unitary pair expansions in the original column convention. Fresh job 4895885, request 5d238b0af52c4f3db34fcb1299076244. |
| GJE3 | b22c3b34ad9e | 10 | 23 | Positive matrix weights and half sum, the cyclic and restricted central character, and the stable annihilator criterion on every given nonzero module at all six signatures. Fresh job 4896003, request e5de0527feb946b7bfd5d5ff098a591b. |
| GJWB1 | e80016925671 | 3 | 3 | Conjugacy and the commutator on vectors, giving the real Lie action and every scalar test from continuous path operators. Fresh job 4896002, request f34ae0739f6a4e51b4f1f83273d13f19. |
| GJND1 | 1d69e5d7f4e5 | 4 | 8 | Existence and uniqueness on smooth moderate spaces, changes of basis, and agreement with the operators of the given Casselman–Wallach finite-length witness. Fresh job 4896074, request 85fe177cb1314e6eb4085808276460e6. |
| GJNS1 | 901e3a9b3ecc | 3 | 10 | The full and paired strings, half-neutral coordinates for every completion in the given dual model, realization at the specified raising operator, and the two parameter lengths. Fresh job 4896176, request 175fb8a5cddd46d498fe7e392300575b. |
| GJSG1 | 4ef70987269c | 2 | 8 | Actual projection kernels and both genuine tests on the original action, including rank zero. Fresh job 4896177, request d6958baec19948948eb6a90f34cf18a4. |
| GJAD1 | c94e7bf15467 | 4 | 8 | Type A smoothness before differentiation, the finite-kernel extension, unique derivatives in the four matrix models and simultaneous transport of length and any predicate on the derivative. Fresh job 4896241, request 0de1361255be4291971570ea8dfa5fda. |
| GJOI1 | 943109d29da7 | 6 | 14 | The character on the full fixed algebra, its greatest proper stable ideal, independence of a lift and the two annihilator inclusions on the ten groups. Fresh job 4896320, request 0b2790039801470c96b59844fbc1f5fa. |
| GJZP1 | 7ac4d15a174e | 3 | 4 | Polar factorization on the native cover, triviality on all one-parameter subgroups, compact operator image and unitarity in arbitrary real rank at zero differential. Fresh job 4896615, request 17e254e9757e408992d85a7488ef0e15. |
| GJPR1 | 68f54fe60381 | 4 | 8 | Principal standard strings, zero padding and dimension, vanishing of the five shifted highest weights, and the exceptional first metaplectic entry. Fresh job 4896673, request 7adbcaa3966b4f919b2e18506c7ae340. |
| GJFN2 | 295613235659 | 5 | 10 | The original test and the invariant ideal on the same action, all ten groups, the adapted basis equivalence and the corresponding unitarity assertion. Fresh job 4896875, request 281602e3efa746f48e4f7da103016440. |
| GJAG1 | 6a69120affdc | 4 | 8 | Augmentation, the cyclic relations, invariance under the full adjoint group and the scalar-kernel characterization on each classical signature. Fresh job 4896873, request fe57afc2cdd948b8a4a983d64446ff89. |
| GJZA1 | 6c72976e25f0 | 3 | 4 | One-parameter tests for the augmentation on the smooth space, uniqueness of the canonical derivative and the simple scalar example. Fresh job 4896874, request 3d484aa5168a4775b65362a968d4ffd0. |
| GJCF1 | 0a5f660aad4f | 5 | 17 | The bilinear transpose and projected matrix units, equivariance under every isometry and the infinitesimal action. Fresh job 4897004, request 06537b6ba78345c3a8c71d5988c9b05a. |
| GJCI1 | fb38c4a60141 | 5 | 13 | Conjugation of the trace dual units, the ordered quadratic element and invariance under the full group. Fresh job 4899086, request dda017341e2d4addb1b51d00bba3334f. |
| GJCB1 | a87ab1dfde47 | 6 | 30 | Reflected matrix entries, diagonal and opposite brackets, the coroot increments and the enveloping relations. Fresh job 4899149, request 0d14301c29cf46c6bac97474c5307ee8. |
| GJCS1 | 31c7c9f7e487 | 7 | 30 | Paired strings, the sharp even orthogonal bound and the exact principal equality criterion, including the metaplectic defect. Fresh job 4899131, request 4bd0da93e2ed4c758269fc13de186393. |
| GJCD1 | 21c71da94a05 | 3 | 6 | Finite subspaces, the compact operator criterion and its applications to the native standard groups. Fresh job 4899364, request 7ab5131f212e4a2d81584cc8c3f96c81. |
| GJPC1 | 0b75c7b97dfa | 5 | 7 | Principal dual orbits, the generator and one-parameter criteria, a scalar example, unitarity and the reduction on the original six rows. Fresh job 4899303, request 088ec359c1a542be98ec20d1b9e4f50a. |
| GJCP1 | 439fba4fa5e2 | 5 | 28 | Reflected operators, restriction, highest vectors, the normalized root strings and the sign of the quadratic scalar. Fresh job 4899630, request d2cbc1e113774261888765009a2a5605. |
| GJCQ1 | 456cd09d28d6 | 6 | 34 | The shifted diagonal and the ordered quadratic action modulo the original left ideal, through the full invariant kernel and on the given classical action. Fresh job 4899651, request dae527a8cab04995a31dad9416419e07. |
| GJDK1 | 8393bc94ca62 | 4 | 34 | The two return times, the deck action, nonzero differential, the parameter bound and the obstruction on each witness. Fresh job 4900092, request 95ed3ee1a4d24d36b79e31040d78e3a8. |
| GJAF1 | 8393bc94ca62 | 4 | 38 | Compact operator images, the finite-dimensional criteria, all witnesses and the sharp small-rank and definite restrictions. Fresh job 4900091, request 529cab79f4ac4bbd9ee67763746a6771. |
| GJSQ1 | 4325b3965619 | 6 | 47 | Lie generators, intertwiners and ideal descent on a surjective image of a stable subspace, with the two directions on every type A witness. Fresh job 4900211, request 7439c66bcec3474b9c10eaafec42f4cf. |
| GJCO1 | 4325b3965619 | 6 | 54 | The sharp scalar bound including the orthogonal plane, finite-dimensional cases, unitarity and the equivalent positive-rank reduction. Fresh job 4900223, request c68458439752430aaf84baa1d5562b56. |
| AC49 | 577a476be3 | 3 | 21 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof), independent source coordinates, the actual quadratic derivative and the flat open at small excess. Fresh job 4894754, request 38d95a2e896e43a288346234db10dd7a. |
| AC48 | 32af6f34c1 | 5 | 17 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof), tensor injectivity and first graph homology on a principal open. Fresh job 4894784, request eecd2074c57649058d055d1bf51fd860. |
| AC61 | e18e44f8d4 | 11 | 33 | [Exactness on the top](../../CombUnipotent/AC/BalancedKernel.lean), [every layer](../../CombUnipotent/AC/LayerIdentity.lean), [integral equality](../../CombUnipotent/AC/SmallExcessIdentity.lean), [two projections](../../CombUnipotent/AC/FullIdentity.lean) and [all signatures](../../CombUnipotent/AC/GoodSignatures.lean). Fresh job 4896278, request c07faefa37504a53873454daac700c39. |
| AC59R | e18e44f8d4 | 4 | 21 | [Maps on the commutative lift](../../CombUnipotent/AC/ThetaMap.lean), exactness on the right and the [maps on images of powers](../../CombUnipotent/AC/PowerProjection.lean). Fresh job 4896278, request 6aa555786bd44ab89ad26a90a43ce0b2. |
| AC56 | 3d7ba36300 | 18 | 80 | [The weighted operators](../../CombUnipotent/AC/WeightedPresentation.lean), [actual comparison](../../CombUnipotent/AC/WeightedCompare.lean) and [top kernel](../../CombUnipotent/AC/GradedTorsion.lean). Fresh job 4895700, request 052ce43e11674fc88e0f1e714696b4fc. |
| AC51D | db93248689 | 2 | 10 | [Native projection and boundedness](../../CombUnipotent/AC/NativeSmooth.lean) after changes to the imported annihilator comparison. Fresh job 4896219, request bf61880e78cc4b7f97bcead164b77ef6. |
| AC51C | ecf708ef8a | 2 | 10 | [Smooth bound on all signatures](../../CombUnipotent/AC/NativeSmooth.lean) after the distribution, parabolic and section changes. Fresh job 4896054, request aa13d1e88bf94c59a57b0d711d5b7b11. |
| AC51B | a739532180 | 2 | 10 | [Smooth projection](../../CombUnipotent/AC/NativeSmoothMap.lean) after the split of the imported oscillator and mixed parameter files. Fresh job 4895899, request eb82d56b640442ff8713a53845171a40. |
| AC51A | 56a7098608 | 2 | 10 | Scope check on the [native smooth realization](../../CombUnipotent/AC/NativeSmooth.lean) after removing the Howe fields. Fresh job 4895490, request 20f822d74bda488981e1f13b9ac9d92c. |
| AC51 | edd896a9d2 | 2 | 10 | [Lemma 8.5](AC.md#ac12-transport-the-thickened-support), intrinsic compact-finite modules, native projection and smooth bound. Fresh job 4894951, request 3538dc8b13794849ae551563fff2ea76. |
| AC57 | ac1550c3ce | 2 | 7 | [All stabilizer fibres](../../CombUnipotent/AC/TopClass.lean), elementwise annihilation in every layer and the exact quotient test. Fresh job 4895573, request d4100c1cbd434691865dcce3af93bb9a. |
| AC56A | c775fa19b3 | 4 | 15 | Compact brackets within the correct level and independent polynomial lifts on [Laurent representatives](../../CombUnipotent/AC/LaurentPresentation.lean). Fresh job 4895601, request 3e68e43b56e5491a89cf79ff7793c089. |
| AC52 | 1ae7eb59ef | 6 | 31 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof) on the actual chart, balanced tensor kernels, graph cycles and trace directions. Fresh job 4895186, request 82386662a8614698aaa5d1a8636c2484. |
| AC55 | 44839f909c | 4 | 27 | Mixed degrees in the [Laurent kernel](../../CombUnipotent/AC/LaurentProjection.lean) of a quotient. Fresh job 4895361, request 1d47b2fa2f784c6e91caa6237c3630fc. |
| AC53A | 7072e306e9 | 3 | 13 | Recheck the affected part of AC53 after removal of the Howe fields in LocalAssumptions. Fresh job 4895465, request 28aac2cd6bb44497af109741ae91f7ea. |
| AC54 | d926c3440b | 4 | 33 | [K4a](ac/strictness.md#k4a-lifting-the-relation-on-representatives), first cycles modulo compact differences, division and the symbol kernel of a filtered quotient. Fresh job 4895199, request 9eb0093ad34b4bf2852ebf8adb6b5ae9. |
| AC53 | 1f102154da | 4 | 26 | [K4a](ac/strictness.md#k4a-lifting-the-relation-on-representatives), compact differences on the full cover, scalar coefficients and the elementwise torsion test. Fresh job 4895158, request 91897f7b052d4787b3d0d46ea1b5167a. |
| AC50 | 46010beb6f | 2 | 16 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof), ambient products of normalized power minors and their actual pullbacks. Fresh job 4894903, request cd065b6cc432450cb921e5f6c93e9a71. |
| AC65A | 0917a60ed7 | 5 | 36 | [P2q](ac/annihilator.md#p2-the-actual-special-fibre) after removal of the old smooth finite-length input. Fresh job 4896719, request 53da3b538085413b8c954b1746d121d3. |
| AC65 | 6b99d00f34 | 5 | 36 | [P2q](ac/annihilator.md#p2-the-actual-special-fibre), the identity-symbol equations and the characters on the specified Lie generators. Fresh job 4896327, request e4bb584cbea943ce8182734065648afd. |
| AC69 | 87ab38d59a | 11 | 44 | [Fixed lengths](../../CombUnipotent/AC/PairedLifting.lean), [averaging](../../CombUnipotent/AC/PairedAverage.lean) and the [actual incoming ideal](../../CombUnipotent/AC/PairedIncoming.lean). Fresh job 4896647, request aacbfef79de54cbe92ffa500a2d5af85. |
| AC68 | bbddee9ef7 | 7 | 46 | [Right quotients](../../CombUnipotent/AC/TensorRight.lean), [mutually inverse maps](../../CombUnipotent/AC/TensorEquiv.lean), [reversal of words](../../CombUnipotent/AC/TensorLength.lean) and [doubled degrees](../../CombUnipotent/AC/TensorFiltration.lean). Fresh job 4896876, request c018b73b71ad433d8ff2acd27ab78aed. |
| ATV | 8a6d07771 | 12 | 46 | [Restriction](../../CombUnipotent/AC/VacuumRestriction.lean), [annihilators](../../CombUnipotent/AC/VacuumAnnihilator.lean), [the two actions](../../CombUnipotent/AC/NativeTransfer.lean) and affected calls through the actual projections. Fresh job 4900464, request a5e341621c3e4ac2a19b3558f6e59578. |
| AHH1 | 21540febe | 6 | 46 | [AH1 and the comparison step in AH5](ac/hom.md#ah5-the-exact-central-parameter) for [#663](https://github.com/jiajunma/unipotentrepn/issues/663). The two commuting maps include both half traces in every polarization. Formal Geyser supplied the two contraction sums. Pending 4902413, fresh job 4902291, request 0dbdf947a1b54d589db888865f0e2495, record 4902534. The 32 theorems and 14 definitions matched the merged inputs and pins with standard axioms and no replay cache hits. Job 4902536 checked the root, reader and all 32 theorem paths with no local fields. The central image identity (21) and the smooth comparison remain separate. |
| AHH2 | c466b37be6 | 31 | 169 | [AH5 and the central part of AH7](ac/hom.md#ah5-the-exact-central-parameter) for [#664](https://github.com/jiajunma/unipotentrepn/issues/664). New shifted restriction, Fischer detection, central image and diagonal quotient results for both tensor laws. Formal Geyser supplied the matching degrees, height and pivot lemmas. Pending 4903894, fresh job 4904002, request b3bfabf5ff1545e7ad366d10a9787a7a, record 4904127. All 126 theorems and 43 definitions matched the checked sources and pins with standard axioms and no replay cache hits. Job 4904123 checked root, reader and 126 theorem paths with no local fields. The painting application assumes the small character and compact commutation. Smooth comparison and nonvanishing remain separate. |
| AHK1 | b58560d074 | 21 | 109 | [Compact covariance in AH1](ac/hom.md#ah1-the-convention-including-both-compact-groups) for [#673](https://github.com/jiajunma/unipotentrepn/issues/673), the block characters in [#677](https://github.com/jiajunma/unipotentrepn/issues/677) and the point definitions for [#680](https://github.com/jiajunma/unipotentrepn/issues/680). Formal Geyser supplied composition, differentiation and contraction. Pending 4905058, fresh job 4905196, request c1cdb88f675a4e9fae3a799ad85934b4, record 4905376. All 63 theorems and 46 definitions matched their sources, pins and kinds with standard axioms and no replay cache hits. Job 4905316 checked root, reader and 63 theorem paths with no local fields. The joint quotient still needs the input central character and can be zero. |
| AHK2 | 32bd8c6b28 | 32 | 70 | Both [principal symbols in (16)](ac/hom.md#ah1-the-convention-including-both-compact-groups) for [#680](https://github.com/jiajunma/unipotentrepn/issues/680) and the [signed null rotation](ac/hom.md#ah2-polynomial-invariants-and-the-filtered-upper-bound) for [#681](https://github.com/jiajunma/unipotentrepn/issues/681). Formal Geyser proofs by Kimi (47) and Codex (14 after handoff). Pending 4905867, fresh job 4905923, request 38b4103980e249f4a8ba5fe84f511318, record 4906036. All 61 theorems and 9 definitions matched the checked sources, pins and kinds with standard axioms and no replay cache hits. Job 4905922 checked the root, reader and 61 theorem paths with no local fields. The graded quotient and compact finite generation in (17) remain separate. |
| AIM76 | 4657e7369 | 9 | 42 | [Quadratic equations](../../CombUnipotent/AC/QuadraticEquations.lean), [joint vector](../../CombUnipotent/AC/MomentCharacters.lean), [transfer](../../CombUnipotent/AC/MomentBound.lean) and [full moment bound](../../CombUnipotent/AC/MomentClosure.lean) in IT2a. Fresh job 4899859, request b3c26511be1c4bbb96893995d061fda0. |
| AC75 | 70b9a3568 | 2 | 5 | [Radical test](../../CombUnipotent/AC/CharacterRadical.lean) and [PBW image closure](../../CombUnipotent/AC/CharacterImage.lean). Fresh job 4897105, request bad54f7845f04268844ff3af01e7e966. |
| AC72 | efb229179c | 3 | 10 | [Coefficients](../../CombUnipotent/AC/RightCoefficients.lean), [right multiples](../../CombUnipotent/AC/RightSymbols.lean) and the [full membership criterion](../../CombUnipotent/AC/RightMembership.lean). Fresh job 4897089, request 33fe65ea324b432daa45e50fd5769345. |
| AC67A | d9510709fc | 5 | 24 | [IT1](ac/ideal-transfer.md#it1-which-right-ideal-acts-by-relations), the complex antipode, transfer and annihilation on all equivariant quotients. Fresh job 4896545, request b08fa48d01bb44e6a16629a1739b0a16. |
| AC67R | d9510709fc | 1 | 3 | [Right spans](../../CombUnipotent/AC/TransferRight.lean) and annihilation on representatives. Fresh job 4896797, request 88a238a4d49a4b51858a8fdabc57b687. |
| AC64 | 58cca44613 | 6 | 36 | [P2f](ac/annihilator.md#p2-the-actual-special-fibre), reduction by the parameter and two-sided Noetherianity for the word filtration. Fresh job 4896274, request c5b9e42ce2b2479ea9c5f48df84119f3. |
| AC63 | 3397f76047 | 4 | 20 | [P2](ac/annihilator.md#p2-the-actual-special-fibre), filtered polynomial ring, grading, central parameter and primeness. Fresh job 4896111, request cfce4fc64f4c455c9044443395614043. |
| AC47 | be7f34ea2e | 10 | 47 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof), the graph operators, universal exactness, flat transport and the cokernel. Fresh job 4894522, request 209263d22c6c40c28209a5df7db5f186. |
| AC46 | 45b5944647 | 3 | 10 | [AC19](AC.md#ac19-the-range-and-the-quotient-chain), smooth boundedness and the two projection formulas at a fixed integral. Fresh job 4894417, request c911fad3012d44ba982160f8dc2b760f. |
| AC45 | c9c82e6f78 | 5 | 19 | [K2a](ac/strictness.md#k2a-local-algebra-for-the-lean-proof), the principal open smoothness and flatness criterion. Fresh job 4894238, request bdd37f37368e4a80b2081658c20a49a1. |
| AC44 | 030e15b9bb | 7 | 32 | [K4](ac/strictness.md#k4-three-terms-suffice-for-the-full-algebraic-lift), the weighted tensor isomorphism and the diagonal graph operator. Fresh job 4894154, request c98f57eec57b4d01a6e0c3fe92bf6704. |
| AC43R | 80feabd9e2 | 3 | 18 | Recheck of the affected relative modules after #365. Fresh job 4894350, request 3cc02c3f5cb9416797c7a4ed1f919159. |
| AC43 | a8438ec01d | 6 | 49 | [K4](ac/strictness.md#k4-three-terms-suffice-for-the-full-algebraic-lift), relative chains, the compact bracket and the native cokernel. Fresh job 4894140, request 5c14abc8c1304f5f8d55010e1f558b9b. |
| AC42 | 963f046f4a | 4 | 22 | [K4](ac/strictness.md#k4-three-terms-suffice-for-the-full-algebraic-lift), comparison of the two symbol conventions at every integer offset and the weighted tensor layers. Fresh job 4893925, request cdf6be15fda843d9bb7c93a301b293a2. |
| AC41 | 091280ca73 | 3 | 12 | [K1](ac/strictness.md#k1-why-excess-one-is-allowed), the image of the source differential and its restriction to the polarization. Fresh job 4893815, request 8c15eba9757649d6bccef9f6668a75b2. |
| AC40T | 683eab2072 | 10 | 30 | Transitive import change in the native comparison. Fresh job 4894507, request 4404070afe024513a2cfd1144365fdbf. |
| AC40R | 85081cf0ad | 10 | 30 | Repeat after removal of the registered oscillator field (#365). Fresh job 4894291, request 1c26172c8729429685c763c583700f2e. |
| AC40 | f0ad92dd78 | 10 | 30 | [AC12](AC.md#ac12-transport-the-thickened-support) and [AC18](AC.md#ac18-the-two-possible-losses), native support, cycle inequality and all four kernel terms. Fresh job 4894038, request b9615a48190e4abe9bd6dad369cb7c43. |
| AC39 | 167f5dd73d | 3 | 10 | [AC02–AC04](AC.md#ac02-leading-terms-and-the-full-quotient), source velocity with the inverse sign, equality of tensor relations and transport to the joint quotient. Fresh job 4893594, request 599a6bf134f749c9b33695bb4c4e7f3a. |
| AC38 | a6417a1abc | 14 | 96 | [AC18](AC.md#ac18-the-two-possible-losses) and [K3](ac/strictness.md#k3-a-filtered-cokernel-lemma), an equivariant comparison on the actual image filtration and its local isomorphism criterion. Fresh job 4893401, request 146aa3238bd54686aacc22691b7f803b. |
| AC37 | 5afdd924cd | 4 | 11 | [AC03–AC04](AC.md#ac04-why-the-image-filtration-is-good), JAMS 8.4 on the actual vacuum quotient for every compatible good source filtration and all dual signatures. Fresh job 4893212, request 9f7c6b58b39648d9b86b99cb6f655368. |
| AC36 | ef7c0c48de | 6 | 27 | [AC05](AC.md#ac05-the-two-support-conditions), lifting both Noetherian conditions through a regular central parameter in positive grading. Fresh job 4893020, request cdf1a4fa7ab949e1a574d3e5c78351fc. |
| AC35 | b62df33279 | 2 | 12 | [AC02–AC04](AC.md#ac02-leading-terms-and-the-full-quotient), restricted generators and weighted quotient comparison given equality of the relation spaces. Fresh job 4892907, request 9a2c1273562a4c77bc27e909b0f9b54e. |
| AC34 | 22560a9636 | 4 | 20 | [AC05](AC.md#ac05-the-two-support-conditions), even full tangent dimension and codimension two for every proper nilpotent boundary. Fresh job 4892788, request 98693c5f3440415ba6dabf4d2968b8d2. |
| AC33 | e1b737e069 | 6 | 28 | [AC18–AC19](AC.md#ac19-the-range-and-the-quotient-chain), two module projections, all four kernel contributions and their rank test. Fresh job 4892420, request 99fcf97279ee476f98846a843f508a02. |
| AC32R | 9f275c070d | 2 | 11 | [AC02–AC04](AC.md#ac04-why-the-image-filtration-is-good), affected part of AC32 after TOP4. Fresh job 4892610, request 1d84ee0e39454f5482d870f48028831a. |
| AC32 | e01d4e8d9a | 3 | 16 | [AC02–AC04](AC.md#ac02-leading-terms-and-the-full-quotient), both prescribed vacuum restrictions, Lemma 8.3 and the image filtration on these models. Fresh job 4892237, request c03bfbed8f5248a9883262ba7e442550. |
| AC31 | 9a1594aa7e | 12 | 88 | [AC05](AC.md#ac05-the-two-support-conditions), saturation, separation and nilpotent boundary torsion in a graded prime ring. Fresh job 4891961, request 6ba5b53d01744ff6ab31dcf2b8f0e196. |
| AC30 | e3431d5691 | 3 | 11 | [AC05](AC.md#ac05-the-two-support-conditions), extension across relatively prime powers and stabilization of compatible module embeddings. Fresh job 4891796, request b9b4248132414bfdbbbbbd4bb09f59c1. |
| AC29 | dfed523fbd | 4 | 21 | [AC02–AC04](AC.md#ac02-leading-terms-and-the-full-quotient), one full polarization and polynomial realization on any Howe pair. Fresh job 4891898, request 4d2c797f6a1d4da2b7e10f54e210a2dd. |
| AC28 | a6edd759bf | 4 | 15 | [AC12 and AC18](AC.md#ac18-the-two-possible-losses), finite length on the entire quotient and removal of the length input from the three algebraic comparisons. Fresh job 4891511, request 227d4f99ac3d4dc4a255937942b5b059. |
| AC27 | f50a81beca | 5 | 14 | [AC18](AC.md#ac18-the-two-possible-losses), finite compact multiplicities on nilpotent symbols and on every realization of the full lift. Fresh job 4891044, request b36be32efcf64d59ae7baa7a6c422696. |
| AC26 | b8655c721f | 8 | 38 | [AC04 and AC18](AC.md#ac18-the-two-possible-losses), central equations, nilpotent support for all finite length sources and all compatible lift filtrations. Fresh job 4890428, request 15421375303945fb8f18b791127d37d4. |
| AC25 | 6fde38d57d | 6 | 18 | [AC04 and AC18](AC.md#ac18-the-two-possible-losses), nilpotent support on the fixed weighted image filtration. Fresh job 4889865, request 8bb52a1c3db744c3a568b6a4b4d32720. |
| AC24 | cf6d7d0c62 | 14 | 46 | [AC05](AC.md#ac05-the-two-support-conditions), polynomial and tangent coordinates, both orbit dimensions and strict half dimension. Fresh job 4889121, request b62f680fc9ab4510a268a5a8dece2ce0. |
| AC23 | e9eef3d5fb | 22 | 79 | [AC05](AC.md#ac05-the-two-support-conditions), finite signed orbits, tangent ranks and the reduction to two coordinate estimates. Fresh job 4888714, request ca5d0b21b7194320b22a18d06dcf572a. |
| AC22 | 0f637085ee | 16 | 66 | [AC05](AC.md#ac05-the-two-support-conditions), central character, reductivity, saturation, projection dimensions and the reduction to #140. Fresh job 4888250, request a87e93fb64814b17a2abd50b1d881e45. |
| AC21 | 1685e15d07 | 17 | 77 | [AC05](AC.md#ac05-the-two-support-conditions), the whole graded support, operator detection and the PBW dimension inequality. Fresh job 4887827, request 810fc98ed30f4107b6252900681915db. |
| AC20 | 4c671467d5 | 13 | 50 | [AC05](AC.md#ac05-the-two-support-conditions), finite conjugacy and the component formula. Fresh job 4887569, request 778fd1487fdf4a2490fd59a1f14bfb67. |
| AC19 | 0030d4de63 | 9 | 41 | [AC05](AC.md#ac05-the-two-support-conditions), dimension reduction and simple differentiated quotients. Fresh job 4887149, request 14c4b3c4c904493ca11e361bc2bdadd1. |
| AC18 | ec64208382 | 12 | 26 | [AC05](AC.md#ac05-the-two-support-conditions) and its applications to 8.5 and 8.17. Fresh job 4886662, request d124f72acaae4061b46fe6b607ee3e51. |
| AC17 | 6fe6ec2d63 | 16 | 78 | [AC05](AC.md#ac05-the-two-support-conditions), closed support on the slice and the forward implication of 8.2. Fresh job 4886411, request f3fa5b3bc6f8424d9685e81ecae15104. |
| AC16 | e9b22ddc2c | 9 | 38 | [Definition 8.1](AC.md#ac06-top-fibres-and-additivity) on the affine slice and the affected bundle statements. Fresh job 4886102, request 1f0a91013a09465390aa9feb9e75653d. |
| AC15 | e5ccafdfc7 | 10 | 44 | [Strict exact sequences](AC.md#ac05-the-two-support-conditions) and [additivity](AC.md#ac07-independence-of-the-good-filtration) under the graded power bound. Fresh job 4885839, request 2b662448184442829d351e2e0848d49d. |
| AC14 | 4803cf2f60 | 8 | 35 | [AC06, AC07 and AC15–AC18](AC.md#ac17-from-representations-to-a-geometric-map) in the complex groups of algebraic bundles. Fresh job 4885696, request fff9fb86f4a54309aa879ef77bdd7670. |
| AC13 | 1aa6e1b323 | 16 | 42 | [AC17–AC18](AC.md#ac18-the-two-possible-losses) on both characters and arbitrary good filtrations. Fresh job 4885527, request 59a6af7b3bed4642928f80ae8e2ea0d6. |
| AC12 | 4d25defb59 | 10 | 46 | [AC06–AC07](AC.md#ac06-top-fibres-and-additivity) and [AC15](AC.md#ac15-restriction-base-change-and-the-first-layer). Both central characters, positive additivity and Lemma 8.13 including the actual tensor product. Fresh job 4885383, request 1308844a960240af9991d25e2a15e8b9. |
| AC11 | f314ffc705 | 12 | 44 | [AC17](AC.md#ac17-from-representations-to-a-geometric-map) and [AC18](AC.md#ac18-the-two-possible-losses). Positive map on the full stabilizer groups, the ordinary fibre sum and the matching graded bound. Fresh job 4885216, request c18faaeb99404e389d6d255aefe7fe84. |
| AC10 | 672e16fd9f | 8 | 55 | [AC17](AC.md#ac17-from-representations-to-a-geometric-map). Descent of regular actions and uniqueness of the quotient class at each pair of orbits. Fresh job 4885174, request d50b92257d1c43a0aff3e2f0ef7af067. |
| AC9 | 2f76f5fc77 | 5 | 35 | [AC17](AC.md#ac17-from-representations-to-a-geometric-map). Exactness after taking twisted kernel coinvariants at every incident point. Fresh job 4884822, request 119a746acb284823a0912886d2649e89. |
| AC8 | b1a990e207 | 8 | 86 | [AC16](AC.md#ac16-evaluation-and-the-stabilizer-quotient). Invariant evaluation at an arbitrary point in JAMS 8.14 and rechecks of the geometric statements, tangent criterion and open sets. Fresh job 4884744, request 3fce3f047b7843b38f35b08ec4df757f. |
| AC7 | 384413ad24 | 20 | 186 | [AC08–AC12 and AC15](AC.md#ac08-which-closure-is-used). Full closure criterion, JAMS 8.7, 8.8, 8.9, 8.15 and the affected regular comparison and stabilizer classes. Fresh job 4884386, request d0289b3496a349128f16a46f896b8509. |
| AC6 | 95ddb49df4 | 5 | 61 | [AC09](AC.md#ac09-realizing-one-change-of-rows). Skew perturbations for the five transfers, including equal and vanishing rows, and restoration of common blocks. Fresh job 4884277, request e9611c1d4ff643498be04afca44884ed. |
| AC5 | 587d44d478 | 4 | 38 | [AC09](AC.md#ac09-realizing-one-change-of-rows). Residual ranks, common rows, transport of a skew line, independent ends and existence of both kinds of strings. Fresh job 4884048, request bef2fc377f264dfd9f4fdb756a299534. |
| AC4 | d77a9a0c0b | 1 | 7 | [JAMS 8.18](AC.md#ac13-a-tangent-test-with-a-possible-cokernel). A closed point detects any nonzero nilpotent thickening of a smooth reduction. Converse, equivalence and localization on principal covers. Fresh job 4884048, request 7023208f78d047029fea4563092b08a0. |
| AC3 | 8169d7f543 | 9 | 38 | [Port adaptations](../../CombUnipotent/ClassicalDominance/README.md) for Mathlib v4.37.1. Two scoped order instances, the drop construction and 35 dependent AC1 and AC2 declarations including both cover implications. Fresh job 4883979, request 2fb4510d049b4577b62be516e9cca859. |
| AC2 | 7965d0a757 | 19 | 132 | [AC01–AC07 and AC12–AC21](AC.md). Source filtration, unique graded map, matched independence, two kernel terms, conditional bound, two-stage comparison and remaining formal statements. Fresh job 4883878, request f3ebf065ca57410e9d24aaed182afd4f. |
| AC1 | c3ba20743d | 8 | 34 | Full classical ranks and joint stratum, [sun123zxy’s forward cover implications](https://github.com/sun123zxy/nilpotent-orbit-classical-formalization/tree/e67911d33af1f99cc17c6c583ff34a138d13c262), admissible dominance chains and reduction to skew specializations. The class and the two closure applications remain conditional. Fresh job 4883674, request 93972ea761054c6eb16877f1d1bc09d9. |
| R103 | 43feabf | 46 | 132 | Integral estimates, their ranges, continuity and registered inputs. Four field projections supply assumptions. |
| HW1 | b4546c432b | 8 | 61 | First surviving degree, proportionality, graph relations and comparison of open tensor quotients. The full bilinear graph uses the column and strictness hypotheses. Fresh job 4883577, request f4420d0996f64c95aa8b62194689c26d. |
| HW2 | 2abe090952 | 3 | 12 | Both Howe assertions when either defining dimension is zero. Finite columns, derivatives and the conditional head and positivity arguments in all dimensions. Historical chains proof superseded by the same theorem in DB1. Fresh job 4883583, request 963f82db001c442c9f728ef5920e866c. |
| HW2R | 58e9a19b | 1 | 2 | Recheck simple_head and positive_simple after replacing the local chain proof with the common DB1 proof in NativeRallisLength. The uniqueness premise is unchanged. Fresh job 4883671, request 9ee967b78cda47ab9bca35f4878f4769. |
| HW3 | c2c735eaff | 5 | 35 | Compact averaging, reproduction with a fixed vector, finite intertwiner tests for a column and the commuting commutants criterion. Projection from a closed relation is open and onto given the stated admissibility, density and rapid generation. Fresh job 4883662, request 1d335c7488624ddf9968b955e619ed70. |
| HW4A | 7cfc5b59d1 | 1 | 8 | Tower recovery and multiplicity for each allowed pair with the column conditions. Only source recovery needs strictness of source projections. Stability and the separating atlases are explicit. Fresh job 4883784, request 6475fd6bd6db4a269eb6d6397b346a6b. |
| HW5 | 7198567af7 | 4 | 35 | Fischer positivity, the polar moment on finite homogeneous function spaces, the span of invariant moments and the real parameter ball. Full support, right invariance and polar density are explicit in the general argument. Fresh job 4883785, request 374cdeb8ed734498b995be35205d6ca0. |
| HW7 | 7198567af7 | 4 | 18 | Radial formula for complex-valued real linear forms, including the zero space, then vanishing in odd degree and quadratic generation in even degree. Assumes a real matrix action with the identity, orthogonal right translations and a dense polar locus. The classical group verification is separate. Fresh job 4883785, request 0fe08453dd7f4ed19a045494d84f2e36. |
| HW6A | 80937e1dc9 | 6 | 47 | Normalized pair and actual compact creation grades. JointHowe for open Hausdorff targets follows from the compact columns, without strictness. Uniqueness of a maximal kernel, existence with length and nonvanishing, irreducibility for a positive joint quotient of finite length. Both zero-member joint results are unconditional on the oscillator. The full bilinear graph also uses rapid generation. Fresh job 4883861, request 9136305167404adfa0f8750f4a5b2d1f. |
| HW8 | 3a95543bae | 1 | 7 | Coefficient extraction, multiplication and exact quadratic generation in every even degree under the polar and rotation hypotheses (#61). Fresh job 4883888, request e15ce16e079e48e7adb6cea6abf017d7. |
| HW9 | 3a95543bae | 8 | 55 | Classical compact polar factorization, real and complex spans, right invariant inner product and invariant generation for unital adjoint preserving actions (#62). The Hom actions and the quadratic centralizers remain. Fresh job 4883888, request 5db7093d77bc4f0d8e64b4c8f57296cd. |
| HW10 | 483fbd1677 | 4 | 24 | Joint factorization and descent of native closure, simple head for a nonzero full lift and positive irreducibility under columns with no extra length input (#26, #27, #66). Recheck Joint after Descent and Finite after NativeClosure changed. Fresh job 4884056, request c95e4583db66403987875fb641951162. |
| HW11 | db7e8bd3e4 | 10 | 48 | Both compact actions on the classical Hom space, rectangular centralizers, commutation on either phase and exact equality of the pure invariant quadratics with the opposite noncompact symbols (#62). The operator comparison belongs to #63. Fresh job 4884039, request 0c428ba2b6424f4b865ca147d3803898. |
| HW12 | 22f3f0aa28 | 1 | 4 | Both signed leading actions on the full polarization chart. All compact invariant quadratics occur and the normal-order remainder does not raise degree (#62, #63). Fresh job 4884166, request ef31158393804393a5ad1c37d04f6e2d. |
| HW13 | aa0b93a89b | 11 | 87 | Coherent kernel isomorphism, selection of bidegrees, both triangular formulas and commutation of the mixed lifts on the actual classical phases (#63). The comparison with Schwartz creation words and lower differential terms remains. Fresh job 4884149, request 926420c726694cf58b3eb46e7aeadfab. |
| HW14A | e4984681dc | 4 | 21 | Both realizations of each homogeneous slot. The Rallis ladder grade is the exact image of the polynomial slot, which also maps isomorphically onto the coherent grade. Rechecked after correcting the base case of the slot induction and importing polynomial extensionality. The compact and differential comparisons remain in #63. Fresh job 4884383, request e3da76f7a2b64136be6c0f0295066d46. |
| HW14B | 5c89bd4eca | 6 | 29 | The two full compact actions, cancellation of the vacuum character and all lower components of the opposite derivatives on one family of Schwartz grades. Together with HW13 and HW14A this proves the triangular comparison in #63. Rechecked after correcting the two inverse matrix substitutions. Construction of the lowest spaces belongs to #64. Fresh job 4884468, request 4670d931139d47449b210a2056a125ae. |
| HW15 | 25e686fe0a | 9 | 42 | Common compact complement modulo earlier full-group translates, vanishing below the first degree, commutation on the complement and both generation statements. This constructs Harmonics and CompactLayers for every normalized pair (#64). Rechecked after correcting the transport of subtypes and the strong induction step. Strict projections remain separate. Fresh job 4884668, request 3e8d6b88fcb146adae442f10402d6fd4. |
| HW16 | 8aa2f59fd3 | 1 | 8 | All normalized real pairs, including rank zero. Open joint quotient comparison, unique maximal kernel, simple head for a nonzero full lift, positive quotient irreducibility and unrestricted bilinear multiplicity one. The unrestricted two-way graph in howe_of_strict uses both strict projections (#65). Fresh job 4884737, request 253e833cde3d4d9f92b39198465e749a. |
| HW17 | 8b0c81687e | 11 | 53 | Controlled continuous norms, finite length along a smooth injective intertwiner, ordered real Lie coordinates on the given finite cover and fixed-scale norm comparison for every nonnegative derivative bound, including zero seminorms (#116). Rechecked the actual components after correcting the topology conversion and the local coordinate proof. The dependence on the scale remains open. Fresh job 4885117, request 09f5aef6f9c54e31ae4d04086733501b. |
| HW18 | 666ab42be6 | 9 | 60 | Real chart differentiation, covariance, strong convergence along lines, Schwartz smoothing with compact windows, scaled integration by parts and the principal term for every finite word, including the empty word, along arbitrary filters (#117). The undifferentiated limit is a hypothesis. Higher order approximation and the Fourier support argument have separate checks. Fresh job 4885222, request 3a55c28a763148419ce43e225be0cc66. |
| HW19 | 507bba72ea | 6 | 32 | Normalized small supports, uniform derivative cost, arbitrary order cancellation for the iterated residual and naturality (#117). Dyadic absorption, uniform induction and closed range assuming polynomial comparison for the real chart, including non-normable domains (#120). This does not prove the polynomial bound of #119 or the Taylor estimate for an arbitrary prescribed kernel. Fresh job 4885307, request 89340ca62c4247a394208dd3ce0c2356. |
| HW20 | e5ed3429ba | 14 | 52 | Nonzero limit, uniform frequency exclusion and polynomial comparison using the rescaled trace contraction. Closed images, strict projections, both directions of the bilinear graph and multiplicity one for every normalized real pair. Both Howe fields hold on its singleton scope, with no registered inputs. Covers all six series, disconnected compact groups and rank zero. Occurrence at a specified level is separate. Fresh job 4885560, request 0df84ffd12b64d008549e9319a9fb90d. |
| HW21 | 52d69dac8a | 7 | 33 | The equivalent translated limit seminorms, change of group and oscillator coordinates, duality and multiplicity on each normalized catalog with the smooth atlas identification, both registered singleton fields and the good-row criterion. Joint quotients for compact-admissible simple Fréchet sources and every full-lift row in the actual histories of §10. The stage definition retains its initial scope. Field-path job 4885790, snapshot 2636461307ceef78, test d0826a9374c99bc7, reviewed 17 HW20–21 roots. The native graph, strictness, chart transport and admissible joint proofs reach no registered fields. The two history proofs reach Duflo through stage data, and joint_howe also reaches the core closure field via stable. The singleton constructs all other fields from the empty scope. The criterion also reads fields of its assumed side. Fresh job 4885694, request d25c14be301a4b07a89200620106d973. |
| HW22 | 425d8231d0 | 9 | 41 | Ordered Taylor formula with uniform seminorm remainder. Compact kernels of every positive order and every positive support radius in all dimensions, and the error for any such kernel on any smooth moderate representation of a native cover. Completes the fixed-window estimate of #117. No registered inputs. Fresh job 4886014, request 6701adad902241458272562140b41394. |
| HW23 | 166815bbb4 | 4 | 18 | Transport of weak tests and composition series on valid charts. Joint quotients from membership of each combined row, the pair fields under the smooth atlas identification, the exact remaining scope including central transfer, and the conditional good parameter application. Fresh job 4886263, request 47e1e1b143874660852a4ecc9b65c0af. |
| HW24 | cd10221952 | 8 | 34 | All appearing scalar problems on the split targets. Comparison with the matrix source, both quotient presentations, good filtrations and restricted duality. Both lists of selected tests are discharged. The two reduced applications retain the other hypotheses and central transfer. Field-path job 4886915 on snapshot c9eda148a4986cd1, test 191121b0fb65a763, also reviewed the registered uses of HW23. Among 22 roots, the matrix comparison, filtration, restricted conclusions and both scalar problem theorems reach no registered fields. The combined and finite pair selectors reach Duflo, closure and the oscillator model via stage or catalog data. The scalar registry supplies its two nonempty fields by the scalar theorems and inherits the others from the empty scope. The test list similarly constructs the model from ordinary presentations. Paths through these records or the forward implications of the equivalences include projections of empty or assumed fields. Neither reduction discharges central transfer. Fresh job 4886790, request fa6410b1b3d34f0587b852ea5f3c1df7. |
| HW25 | 6b54259e53 | 14 | 82 | Continuous intertwiners from the normalized oscillator to the actual completed product of two simple factors. Both uniqueness assertions, multiplicity at most one, graph on the occurring tower labels and injective contraction for a specified dual. The first staging attempt exhausted node scratch space. The successful replay used the same frozen inputs on another node. The converse is tracked by #186. Fresh job 4887118, request 53affa46c56341e6972386d81b090aa9. |
| HW26 | 360c4ba1d2 | 9 | 25 | Dense invariant projections with a smooth moderate first factor, both oscillator restrictions, open realization of a simple target, compact expansion and uniform scalar coefficients in any specified smooth dual. These results handle the scalar part of inverse contraction in #186. Fresh job 4887413, request 62e372311381494eadc9c591108e1b64. |
| HW27 | 7cdf712f44 | 16 | 46 | Weighted packet bounds, Hilbert approximation and the projective estimate on any open Schwartz quotient. Unique inverse contraction on the entire Hom space for a simple target, descent and equality with the simple head on the contragredient input, including row, domain and graph value on every normalized tower. A specified smooth dual is required for this comparison. Completes #186 with HW25–26. Recording job 4888126 read the same result after scratch exhaustion on 4888110. No replay was repeated. Fresh job 4887991, request fccfc78103fb4c9fa1f8d4785532fcca. |
| HW28 | c0754afaef | 17 | 57 | Full source isotypic quotient for every normalized real pair, including the zero lift. A minimum rank compact operator, closed projections and a bilinear inverse on pure tensors prove open surjectivity. All continuous source maps are classified by the continuous dual of the full object. The common kernel, normalized topological product equivalence and occurrence in both graph conventions complete #200 for a specified smooth dual. #208 addresses its existence. Fresh job 4888628, request 8cc5b7ec62124a02b42f1179f47d3d04. |
| HW29 | 2c1fd29ee1 | 20 | 70 | Every Casselman–Wallach action on a native real classical cover has a smooth contragredient, including zero and reducible cases. Compact finite stability, reversed annihilators, the orbital integral, the right radical, simplicity and biduality are proved. The full isotypic quotient, occurrence and graph comparison now start from a single simple source. This closes #208. The algebraic quotient of §8.2 is separate. Fresh job 4889140, request 5e3ba71213e640e0b3be7bddbf5b2574. |
| HW30 | 2c6c728ba3 | 4 | 21 | Exact commutator, compact covariance, coefficients and group laws on the normalized polynomial module and its full algebraic quotient. This proves #234, the bracket of #228 and the compact and rational formulas of #229. The compact differential and the chain conditions of #50 are separate. Fresh job 4889205, request 4032b82c11594278bb607c635e6526b7. |
| HW31 | 6356ba750a | 8 | 36 | Full action for every source module. The vacuum derivative on either sheet agrees with the quantized scalar. The five statements of #228–232 and the combined realization of #242 are unconditional with the indicated cover and chart data. The two chain conditions of #50 are separate. Fresh job 4889440, request b5fb1efd68f54860801db5ea145e8230. |
| HW32 | d313e4052b | 2 | 8 | Ascending chain condition for any HC module with a compatible good filtration, applied to every realization on the full algebraic quotient with the source sheet and finite source length. This solves #233. The descending chain condition in #50 is separate. Fresh job 4889521, request ba446808e9214569a3c73de273cf22a6. |
| HW33 | 5324465008 | 4 | 18 | Density on both sheets and finite multiplicities under restriction to the preimage of the real compact form. Tests are arbitrary finite-dimensional representations. This proves the restriction step of #238. It does not assume or construct an extension of each test. The initial fresh replay at c7331692 (job 4889867) passed. The LocalAssumptions change in 0acc78df affected all four modules. This row records the new replay. Fresh job 4890009, request ef120b0f6d9e4c4ea1fdf8f7104109cb. |
| HW34 | ef53c7076d | 16 | 80 | Algebraic finite length for any classical cover with a compatible good filtration and finite compact multiplicities, including zero and reducible modules. Both sheets, a uniform tensor polynomial, a spectral bound on all nonzero subquotients and a finite detector. The application to #50 assumes finite compact multiplicities, never finite length of its target. The three named interfaces of #277–279 are tracked separately. Fresh job 4891263, request e9b0468e302b46418e72d8438c6f8df4. |
| HW35 | 6967db085b | 3 | 6 | Three uniform algebraic statements completing #238. The ambient polynomial descends to every subquotient including zero (#277). One compact topology and choice of directions work for every rational action on the same cover (#278). Scalar convolution on locally finite algebraic modules gives a finite image bound, factor multiplicities and strict dimension drop (#279). HW34 supplies the general criterion and its full quotient application. AC28 supplies the compact multiplicities in that application. Fresh job 4891828, request cc36a3cd200142398e778ae78f58104b. |
| HW36-38 | b4077b8a59 | 33 | 136 | Reversal of the normalized oscillator including the symplectic sign, vacuum and central action. Both one-sided occurrences on the given covers agree with the projections of the smooth paired graph. Every nonzero paired map to simple factors is an open surjection. All components and rank zero are included. No automatic continuity statement is used. For the algebraic quotient, #272 proves uniqueness under the column condition, #275 proves descent and the head criterion, and #273 constructs the columns under degree generation. The generation theorem of #274 remains separate. Fresh job 4892613, request a0f7ef90333947939863dc35a3cff9f3. |
| HW39-43 | 339743de4f | 59 | 261 | First degree, generation and the simple head of the full algebraic quotient. Compact-finite duality for finite-length modules, contraction into finite tensors, multiplicity one and the bijection on both polynomial occurrence sets after exchange. On the given real pair the smooth vacuum span is identified with the polynomial model, including both compact sheets, the relation subspace and the weighted quotient. The passage to the smooth Hausdorff quotient in (10.2) is separate. Fresh job 4892952, request 93375385767e4cfd9ee4c9f81805f008. |
| HW44-46 | fbe10e202b | 19 | 63 | For the specified finite source coordinates, the two surjections of JAMS (10.2) on the actual compact-finite parts, including the matrix integral of 6.12 under its corrected bound. Compact infinitesimal balance for the source polynomial action. Rational extension of both deck summands on every real compact lift. The construction and uniqueness of the differentiated source and the use of both kernels in AC33 are separate. Fresh job 4893180, request 5df8268c2f734895a16a499f9148d1d9. |
| HW47-51 | ac0c071736 | 28 | 105 | The compact-finite action and its uniqueness on both real factors, both projections on the specified covers in AC33 with the two actual kernels, the polynomial quotient map with its kernel and both sign transports. The loss formula requires regular descent, a nonempty target shape and a bounded source. It does not prove the lower estimate. Frozen with e766dc3a after the changes in #351 and #365 affected all 28 modules. The seven unaffected modules still apply to the integrated revision. See HW49-51S for the other 21. Fresh job 4894144, request 70d2a84f72c64c9b83370c156d2c3ffb. |
| HW49-51S | ac0c071736 | 21 | 69 | After the change of real coordinates in #389, replayed the 21 affected modules of HW47–51 against the updated definitions. Includes the two actual projections and the application of the six-filtration comparison. No change to the seven other modules or their imports. Fresh job 4894425, request 4ed7501f3ce6422e943af6f7a47da1ef. |
| HW52-58 | 1a97137658 | 29 | 87 | The full algebraic history, the two prescribed projections, pullback of good filtrations and the marked upper estimate for all histories. The three marks coincide and the top kernel classes vanish if the integral weak class dominates the painted weak class. The lower bound is separate. Fresh job 4894580, request 896fc1fafbeb444ca86546f86bbc22ce. |
| HW59-62 | c22f2f82d2 | 9 | 53 | For the preceding integral realization, apply a single weighted lower estimate on the normalized sections. The real comparison implies the signed formula, which implies this estimate. The empty and one-row cases need no induced calculation. The three marked histories and all intermediate quotients agree under the estimate. The section calculation remains in #17. Frozen with 322f9ca8 after the #391, #313 and #436 dependency changes superseded the checks in 4895191, 4895328 and 4895809. Seven unchanged modules apply to the integrated revision. See HW62S for the other two. Fresh job 4896091, request 008927b811a44130b03bcb6e55cee328. |
| HW62S | c22f2f82d2 | 2 | 14 | Replay the 14 declarations of IntegralInduction and PaintedEquality after the change in annihilator imports through RecordedTiny and the removal of WallNumbers. The weighted bound is conditional on the section input, as in HW59–62. Fresh job 4896379, request a8bd3c5a4bf64163afced96cc2adeca1. |
| HW63-66 | ba4dabf88a | 14 | 49 | C6 on the given pair module and its stable lattice. Compact averages and the residue action give the auxiliary multiplicities. The ascending condition there and clearing each constant section imply a uniform power, finite length and finite generation at the chosen parameter. Constructing these data for the normalized sections remains in #335. Fresh job 4895028, request 27e4aea8a3d04dc2838beb8326985029. |
| HW67-69 | 2b906f0ac2 | 9 | 35 | C6 for shifted homogeneous columns and a finitely generated stable lattice. The proof derives the auxiliary ascending condition and the individual clearing powers, then applies HW66. The actual compact realization and the calculation of the symbol are still due in #335. Fresh job 4895476, request 7dabe62d99474e078dcc033ad389907e. |
| HW70-72 | 671fa8d052 | 8 | 48 | C6–C7 give both punctured identifications from generation on Noetherian coefficient blocks. The shifted free block calculation supplies homogeneous columns and applies HW69. Constructing the normalized family and proving its generation remain in #335. Fresh job 4895508, request 56038f73eb534784a8c11fb4515a98da. |
| HW73-75 | 0da901debb | 10 | 38 | A single finite homogeneous enlargement of the initial lattice gives the two punctured isomorphisms from the first unit point, compatible evaluation and block hypotheses. Compact action and RS20 are in #524. The inducing family and first point computation remain in #335. Fresh job 4895685, request 3771cc3355e342c38fdfcec299476ac5. |
| HW76-78 | 60211928e5 | 5 | 24 | The finite scaled Lie module, compact translates and both punctured identifications on one enlargement under the bracket, covariance, point, grading and local generation hypotheses. The realization and symbol remain in #335 and the joint class comparison in #336. Fresh job 4895819, request a6673631574c4b938b47bd2a4d03d56f. |
| HW79-82 | c1708173d6 | 9 | 35 | Local span at (1,z), generation inside the smaller lattice, projected columns, evaluation and coordinates on the full fibre, then the finite compact family under the remaining hypotheses. #541 concerns the first point. Realizing the action, supports and blocks remains in #335. Fresh job 4896005, request 019524a5d14246f583ec2068a5f2a0fa. |
| HW83-86 | d4c4d52daa | 5 | 19 | The actual point quotient over the scaled operators and comparison from a finite polynomial coordinate action. Finite homogeneous lifts work in every split block. The combined local argument needs the action, local blocks, parameter, multiplicities and symbol comparison on the original model in #335. Fresh job 4896030, request 3f072ff088484fc4b2607f6907c883eb. |
| HW87-90 | 7337f8d7ed | 11 | 48 | Full stabilizer invariants for every real endomorphism on a finite dimensional classical space. Includes the actual cover ring with its inverse vacuum character. Further application to the inducing model, the middle coordinates and the module in C5 belongs to #335. Fresh job 4896223, request 67bb2ee99bf44282a9f3a01b3dd78e10. |
| HW91-94 | 0814427246 | 11 | 50 | The actual split element of every real isotropic decomposition, compact Levi invariants on the given cover, and Laurent polynomial recovery of both conjugated coordinates for all middle nilpotents. Includes empty blocks. Finiteness on the full source module and the scaled differential comparison remain in #335. Fresh job 4896323, request 8808e02369bf4952bc2483fe12402650. |
| HW95-97 | cf4af12a15 | 9 | 24 | A normalized compact Levi mean, descent of regular coefficients and replacement in finite relations with arbitrary vector values. Replayed the 12 affected declarations of BaseDeck, BaseInvariant and WittBase from HW89–92 after switching to AC.Joint.expand and factoring out the compact invariance test. Twelve new declarations. Finiteness on the effective symbol module remains in #580. Fresh job 4896433, request 3ef89105f4054b9eb131aca0018de109. |
| HW98-101 | 67da4303bf | 11 | 52 | Snapshot 9a8848b7 with the eleven new modules. One exponent on the full source module and split recovery on the real Witt decomposition over every scalar algebra receiving the annihilator quotient. Includes both empty blocks and all nilpotent layers. This is the matrix part of CF1 in #580. Generation of the covariant module still requires the regular coefficient argument. Fresh job 4896509, request 30e1d024efae4b9f9eda5a73149653c5. |
| HW102-105 | 05b5f5359b | 10 | 27 | Finite type of the target algebra and Noetherianity after adjoining regular coefficients. A finite subset generates the given regular covariants over the total coordinates. The two recovery tests are proved for the classical cover. The unit and Laurent applications and the comparison with the scaled operators need the respective specialization data. Fresh job 4896689, request 5518ca92ace445369f5b6902e1bef65d. |
| HW106-109 | 80d4690c51 | 10 | 36 | The effective coefficient quotient, its Laurent extension, stability under the coordinates and the two applications of CF3. The unit comparison with the operator module requires the onto section map, its point kernel and the action on values. Identifying these data for the normalized induction remains in #335. Fresh job 4896816, request 763c07ed4f114e3996b69df9b50e2e7a. |
| HW110-113 | 2a33491bcf | 8 | 40 | Inverse restriction on the classical compact cover. Both sheets, exact extension, finite translates and scalar equivariance for the real compact subgroup with continuous matrix and vacuum coordinates. Fresh job 4896929, request bd4b4ff0cb8040bf98d9d078c73e3b0e. |
| HW101S | 67da4303bf | 2 | 6 | Rechecked the six affected declarations in EffectiveCone and EffectiveWitt after the removal of LocalAssumptions.smoothFinite. All other declarations in HW98–101 have unchanged dependencies. The same scope applies. Fresh job 4896689, request ec5f2a978e854bf5921b40ba027b99f8. |
| R108 | 32ac3f5 | 1 | 5 | JAMS 6.10. |
| R109 | 26165ec | 1 | 2 | Definition 6.9 and the first integral quotient. |
| R110 | 8a324bf | 1 | 4 | Joint convergence and the second quotient. |
| R111 | 43feabf | 111 | 543 | Combinatorial and counting targets. Supersedes the rejected R104 request. |
| R114 | 0b0a4af | 2 | 6 | Counting 10.8. |
| R117 | cba8041 | 3 | 23 | Coset, external tensor and even-subgroup induction. |
| R120 | 43feabf | 3 | 33 | Diagonal branches, diagram models and Counting 8.4. |
| THA | b9c7c9f7 | 9 | 42 | Good filtration, admissibility, stability and the ascending chain condition on full smooth lifts at all ranks. Job 4883388 ran out of time before producing evidence. The retry used the same input hash with the updated dependency seed. Job 4883604, request `7f7ecc54cb984edbb7651afda4ca72ff`. No registered field paths on the theorem roots. |
| THB | 87e22dd5 | 1 | 4 | Corrected JAMS 6.12 on the actual integral quotients, including contragredience and the bound for the same witness. Job 4883539, request `425ca0ad14e242d68ab8dafa11a7717f`. No registered field paths on the theorem roots. |
| THC | 7a5a9b7e | 13 | 76 | The trace band, a uniform compact eigenvalue on nonzero factors, Haar detection and strict intersection with one finite range. Job 4883706, request `5c367e030b6149de9cf3460b96286e65`. No registered field paths on the theorem roots. |
| THD | c3fb8425 | 9 | 57 | Compact multiplicity, algebraic quotients, a common polynomial and the descending chain criterion for an equivariant operator on Hom spaces. Job 4883777, request `8fb01a7ba6684092a4498ee1b5b0429d`. No registered field paths on the theorem roots. |
| THE | 967a1871 | 8 | 57 | Dual real axes, signed trace tensor, compact coordinates and finite length from the ascending condition and admissibility on the actual covers. Job 4883891, request `49fc3003460b47289aa0cd38ab50a765`. No registered field paths on the theorem roots. |
| THF | 71e5eb9c | 6 | 30 | Full closure at all ranks, arbitrary input length, both integral quotients, the same projection and the corrected loss. Recheck the six affected modules after discharging the registered length input in NativeClosure and NativeLift, including the alternate proofs, differential comparison and zero-member special case. Job 4883910, request `203ee2804d1b4fa99baff010efe37c24`. No registered field paths on the theorem roots. |
| THG | d9bdb473 | 25 | 120 | Full and integral scalar comparison on both sizes in JAMS 7.10, both orders and downstream applications. Recheck 118 previously recorded declarations after changing the scalar category proof and removing the closure hypotheses in the Rallis chain. The remaining 2 are new. Job 4884028, request `37181bdd0b7e4f7e85b7862c02aae13e`. Reviewed 91 theorem roots. There are no registered paths on 7.10, the order bounds or support_closed. Other uses are bilinear Howe and character independence. The reverse implication of support_iff constructs the entire record, supplying closure by proof. |
| THG2 | f498bb17 | 4 | 8 | Recheck the eight affected statements after the changes to NativeRallisOpen and NativeRallisTarget. The later THJ batch replaces the uses of bilinear duality. Job 4884160, request `e33769f0094e4953b4f596c85d074cb6`. Six theorem roots. Two paths to bilinear Howe and two to character independence in the earlier version. |
| THH | 24c1eb84 | 10 | 30 | The two compact vacuum tests, reduction to invariant homogeneous polynomials, restriction to the polarization and the two signed raising operators. Job 4884227, request `b9c67e301d0847cd84362eb37ed7f70d`. No registered field paths on the theorem roots. |
| THI | ba48cbd1 | 3 | 13 | Both vacuum characters, compact images, cyclicity, multiplicity and simplicity of positive scalar quotients at every rank. Job 4884274, request `3c0acf7a57c140cba172797cd0bf3e2b`. No registered field paths on the theorem roots. |
| THJ | 33c68067 | 23 | 114 | Vacuum proof of 7.9(e) on both sizes and all signatures. Recheck 110 recorded declarations affected by changing the proof and removing bilinear duality from the scalar family, sums, strict sequence and 7.12. Four declarations are new. Job 4884368, request `b91df21e36534bf9b0e3647fe0337b52`. Of 85 theorem roots, 70 have no registered path, including both versions of 7.9(e), the smaller tests and all scalar comparisons. Thirteen use only character independence. The two remaining roots, support_iff and of_independent, construct the whole support record from this one condition. Both the pair and Siegel supports are empty. |
| THK | bc06d816 | 1 | 2 | Recheck the two reductions to pairwise character separation after removing all bilinear inputs from the support. Job 4884427, request `793d10ec542549eb8273e49649c3e267`. Both proofs construct the support record. The equivalence and the application now require only separation of inequivalent simple characters. |
| THL | 355a0a52 | 3 | 9 | Recheck nine declarations in the measured 10.6 application after the change in diagrams and the embedded scalar family. Job 4884456 exhausted local storage during staging. The same frozen source passed on another node. Job 4884509, request `43283944c8f0490a854316fce0305b58`. Seven theorem roots. Only doubling_outputs uses a registered field, characterIndependent. The explicit parabolic transfer and smooth pair hypotheses remain. |
| THM | 19ae181e | 9 | 30 | The degree-zero column, detection, continuous multiplicity, both closed relations, comparison of open quotients, unique simple head, positive quotients and the prescribed integral criterion for every normalized pair with a simple source containing the inverse vacuum character. Job 4884667, request `0c2e2e6e99e84032a84d6206bc317134`. No registered field paths on the theorem roots. |
| THN | af382b90 | 6 | 22 | Isomorphism of the two compact character spaces on every nonzero open joint quotient of a simple source. Native multiplicity and both relations at degree zero. Isomorphism for one finite-dimensional member or under strict projections. Job 4884722, request `b21373374cf9410fbb80bc50c60892b1`. No registered field paths on the theorem roots. |
| THO | b2642fda | 10 | 27 | Equality of integral radicals and canonical comparison of the projections for arbitrary smooth duals, measures and Casselman–Wallach sources. Simple heads for positive nonzero quotients of simple sources, prescribed evaluations and word detection. Job 4884963, request `c35a18dc51494d50aaed650332b0c1f8`. No registered field paths on the theorem roots. |
| THP | 03904188 | 2 | 7 | Absolute convergence and positivity tests with a prescribed invariant source metric and Haar measure, and uniqueness and scaling of the normalized integral quotient metric. The diagonal tests assume the stated overconvergence and range on one realization. Job 4885005, request `7672894ade594c2eab203791c3b5e52c`. No registered field paths on the theorem roots. |
| THQ | c4e56e5f | 7 | 41 | Monic annihilators on the full representation. Ordered trace tensors, conjugation and the identification of the common real characteristic set with nilpotent matrices using the first dim V power traces. Job 4885152, request `a326448619f84714b23653e93948cb5d`. No registered field paths on the theorem roots. |
| THR2 | 045ed1e4 | 9 | 45 | First variation on a real conjugacy class, contraction in every real form, compact frequency sets and finite ordered equations with explicit principal symbols. Job 4885195, request `9057e98b60414bd8913b6f91560d9229`. No registered field paths on the theorem roots. |
| THS | 70b200b5 | 2 | 9 | Coordinate velocities and first-letter-first equations for arbitrary choices of generators on the actual native product chart, with the coadjoint formula and contraction on the finite cover. Job 4885223, request `76f4a1594fee4995a7653588ca7bc1a7`. No registered field paths on the theorem roots. |
| THT | 8c492ceb | 7 | 25 | Fourier derivatives and division, limit equations on compact frequency tests, and detection of a point in the distributional support. Job 4885311, request `7d8e7c98fa944473881cdf4d6338e59d`. No registered field paths on the theorem roots. |
| THU | 232c1de6 | 6 | 21 | Forward transforms, signed jets, continuity and nonzero detection for scalar limits on the product chart. Vanishing of every positive degree trace symbol and simultaneous contraction on the finite cover. Job 4885386, request `7de583834f914242a15e967fcdbf1ea8`. No registered field paths on the theorem roots. |
| THV | 8298cc26 | 6 | 49 | Finite separating tests and open images, small complete labels, the standard cover and the normalized oscillator tower. Closure, multiplicity and uniqueness for fixed source. Job 4885489, request `a4c77d6bee7c4eb88ccb65a4fba67a5c`. No registered field paths on the theorem roots. |
| THW | ea6149ab | 5 | 26 | Projections from the completed tensor, model comparison, independence of normalized choices, and occurrence for a simple source exactly when the full lift is nonzero. Job 4885505, request `97a7d5ea2cc74d529d1d9edc28731a48`. No registered field paths on the theorem roots. |
| THX | 7bdb024c | 3 | 14 | Smooth closed submodules and composition series for all objects and their full lifts. The finite-length part of the scoped inputs for the native category. Job 4885538, request `2e7697d3e9044202a85e67c1a37f886e`. No registered field paths on the theorem roots. |
| THY | a807505d | 6 | 53 | The two quadratic characters on the actual real groups and their stage formulas. The three initial cases, including uniqueness of the genuine sign at zero, and the initial simple unitary labels. Job 4885649, request `be64643082c84bf1a092e08325f346e0`. No registered field paths on the theorem roots. |
| THZ | 3b874086 | 2 | 12 | Reverse uniqueness, the graph bijection on occurring labels and all seven smooth inputs for arbitrary normalized towers, actual pairs and native categories. Job 4885678, request `591695a2e66d4c479dbd5d99b205655c`. No registered field paths on the theorem roots. |
| THAA | c0752448 | 9 | 66 | Unique maximal kernel and simple positive quotients on the tower. Formula (3.16) at every extended painting, the two sign permutations, choice independence, genuineness, finite length and the projection on every tensor. The simple-head criterion also applies after the two twists. Job 4885779, request `6f9c675f7ebb4c1a80a53500336af670`. No registered field paths on the theorem roots. |
| THAB | 53995afb | 9 | 41 | Finite compact source, tensor expansion, normalized Haar section, identification of (6.8) with the full projection, unitarity and simplicity for a simple source with nonzero lift. Job 4886129, request `79be0f7fe264486dac615e42aa834193`. No registered field paths on the theorem roots. |
| THAC | 0d2a2554 | 9 | 37 | Compactness is equivalent to real rank zero. Arbitrary decay on the source, convergence and overconvergence, smooth dual, integral with bounding constant equal to Haar mass, full exponent on the full lift, unitarity and growth on all compact predecessor rows and fixed vector criteria. Job 4886331, request `05334fa373cf4fef86218f02d5d6df2c`. No registered field paths on the theorem roots. |
| THAD | c3aa853c | 12 | 47 | Genuine cancellation in dimension zero and the nonscalar reflection in dimension one. Both character spaces, nonzero pure classes for any small nonzero predecessor, initial and one-row irreducibility, unitarity, genuineness and coefficient order. The actual section and both twists. Job 4886668, request `fc9185ee835342ac9f41b2a7c1b75879`. No registered field paths on the theorem roots. |
| THAE | bf10255f | 10 | 42 | The complex linear functor on full lifts, descent of continuous functionals and the kernel description. Right exactness for smooth Casselman–Wallach representations, preservation of injections for compact sources and passage through both row twists. Job 4886849, request `19109b2a0d0c465eb5480e49dfe580a5`. No registered field paths on the theorem roots. |
| THAF | 689b4272 | 13 | 79 | The deletion margin, smooth integral step and comparison on completed tensors. Positivity, genuine action, sharp order, nonvanishing and kernel tests for the twisted row, with the preceding hypotheses discharged for two rows. Job 4887123, request `9fb0bc26aaa64053a54ab2d5bb4babae`. No registered field paths on the theorem roots. |
| THAG | 471e33a7 | 13 | 78 | All heights of the integral iteration on extended paintings, comparison for arbitrary source and normalized oscillator intertwiners, transport of both quotients, and the precise tests for agreement with nonzero simple full rows. Job 4887367, request `668b41c942674a72aefbc9093a761830`. No registered field paths on the theorem roots. |
| THAH | 78f743a3 | 9 | 55 | The exact smooth transpose, uniqueness of contragredients, independence of coefficient orders and the normalized lift of any prescribed unitary form. Job 4887726, request `3bfc1c326b144328a340f26690c9606e`. No registered field paths on the theorem roots. |
| THAI | 0e8fce83 | 11 | 63 | Intertwiners on integral classes, the transpose and adjoint with their Haar factor, preservation of injections and open surjections, exactness for a unitarizable middle term, and the corresponding twisted rows. Job 4887929, request `49458cf3cee84f98a9faa47eea5e577d`. No registered field paths on the theorem roots. |
| THAJ | c8d8bde2 | 13 | 74 | The trace Casimir, skew derivatives, compact reduction, the dyadic moment estimate and recovery of the original topology for every invariant inner product on a Casselman–Wallach action. Job 4888117, request `0b50561b2c844146bfd5051cebdc4908`. No registered field paths on the theorem roots. |
| THAK | 3e6dfdb3 | 7 | 31 | Compact Sobolev topology on both sides of the specified dual, the stage and integral rows, normalized induction, successive doubling and the marked comparison for unitarizable sources. The initial residual statement retained generation. Job 4888317, request `adf56ca41dcb41a5a05b2047a78193bf`. No registered field paths on the theorem roots. |
| THALM | 0af9f9aa | 13 | 62 | The strengthened residual comparison without generation, compact projection of weak jets, the full closed domain, strong derivatives along all real lines, the stage assertion under Casselman–Wallach and the actual completed theta rows. Includes the 25 targets of rejected job 4888481 after its node ran out of staging space. No targets from that failed request were registered separately. Job 4888594, request `ea468b6422b1475390fec416cdd9b01a`. No registered field paths on the theorem roots. |
| THAN | fa99b9ea | 17 | 71 | The energy estimate with a bounded symmetric part, normalized nets, propagation through a central polynomial and recovery of compact smooth topology for arbitrary exact-cost Hilbert norms, including the paired dual. The first field probe on a new worker was discarded after a Mathlib overlay mismatch. All 58 theorem probes gave empty paths on the corrected dependencies before replay. Job 4889098, request `df2dd9f916124b54baba95244ccc4afd`. No registered field paths on the theorem roots. |
| THAO | 15691297 | 11 | 51 | Dense powers of the shifted compact Laplacian, the estimate for the specified pairing and its unique realization in any prescribed exact-cost completion. Includes JAMS 7.5 on charts, 7.12 on row families, 10.6 under the marked orbit and real induction hypotheses, actual integral steps and rows. Longer full rows use the suffix tests. Job 4889329, request `cff16caa855e4b4faf4f2ed8547519ce`. No registered field paths on the theorem roots. |
| THAP | d8050a46 | 11 | 42 | Compact source, one Fock vector and compatible continuous retractions on the full and integral quotients. Exact polarization size criterion and sufficient tests on a compact step with tested tail. Two rows with compact source except for an equal metaplectic pair of rows. No cycle prediction. Job 4889768, request `89d1f32544b540e39d0cedfc0a9b8e76`. No registered field paths on the theorem roots. |
| THAPV | db58eaeb | 11 | 42 | Recheck THAP after 0acc78df added the duality scopes to LocalAssumptions and changed the imported dependency graph. The 42 declarations are unchanged. Neither additional field occurs in the proofs. Job 4890005, request `559b1b8786294029ad4012f141e8d17e`. No registered field paths on the theorem roots. |
| THAQ | 7b2bf96e | 6 | 17 | Both actual twists at a compact metaplectic tie. One source vector works for the vacuum of every next pair in the full and integral lifts. All compact two-row iterations pass, with simple unitary genuine full row of the prescribed order matching every integral model. No cycle assertion. Job 4890354, request `b1e4b94d38a14f3a82694e69a5922b37`. No registered field paths on the theorem roots. |
| THAR | 3fc6565b | 10 | 33 | Every painted step with compact source or compact target. The actual twists and vacuum yield all suffix tests, a nonzero simple unitarizable genuine smooth row of the specified order, equivalence with every integral model, and recovery on the unitary completion. The remaining cases with both members noncompact and the associated cycles are separate. Job 4890819, request `e3f02e804c934608ada33e9275d41df8`. No registered field paths on the theorem roots. |
| THAS | bdc08387 | 8 | 51 | Every exact source exponent extends to the same operator norm estimate on the completion. The inverse adjoint realizes the prescribed smooth dual with the inverse cost. Both actions are jointly continuous, with compact isometries and compatible Riesz transport of mixed derivatives. Identification of all smooth vectors is separate. Job 4891226, request `eef2ec329c91443d90ae30c800b3da47`. No registered field paths on the theorem roots. |
| THAU | fcbb3a6e | 8 | 46 | Any normalized pair, ordinary Haar integral and chosen smooth dual admitting the indicated integral model. A coefficient with strictly positive polar factor and inverse source vacuum phase propagates through the two matrix quotients. The recursive compact character condition on all painted rows gives a nonzero full representation and a genuine simple unitarizable integral quotient of the prescribed order. No equality of the two labels is inferred. Job 4891685, request `92bd37e302fd4a91a1f3fdbcfa9f6fae`. No registered field paths on the theorem roots. |
| THAV | db543571 | 6 | 40 | All initial compact character tests and the adjacent exponent test including twists. Every two-row D* painting and every balanced two-row D painting passes. An explicit D* family in odd rows has source signature (2r,2s) and target signature (2(r+s)+t+1,2(r+s)+t+1). Both groups are noncompact for r,s positive and t nonnegative. This proves full nonvanishing and a simple unitarizable integral quotient, leaving the projection kernel separate. Job 4891818, request `b8ebb22532734ad09c15bf1d249d7239`. No registered field paths on the theorem roots. |
| THAT | b94796b8 | 10 | 43 | Every exact-cost Hilbert completion of a Casselman–Wallach action on a classical cover, with no unitarity or nonzero requirement. Continuous linear identification with the weak compact domain, both strong mixed derivative tests, closed embedding of full jets and recovery of the contragredient by the inverse adjoint. Applies to both full-lift conventions and all full and integral painted iterates, with the actual reduced pairing before and after twists. Job 4892278, request `99fd637f731e46e283889f175db88eda`. No registered field paths on the theorem roots. |
| THAW | 18d4fa91 | 12 | 53 | The nonzero unitary integral quotient is the simple head. Exactness and detection prove that the same open projection is injective at equality of the top cycles. Both twists, completed tensors, the exact Haar integral on pure tensors, the pairing and its order are covered. On every painted orbit the two bounds and the central and primitive statements remain explicit. Compact steps are unconditional. The aligned test alone does not prove injectivity. Job 4892578, request `db1bc556822147498a426d1af21bbc78`. No registered field paths on the theorem roots. |
| THAX | 1e17aad4 | 9 | 48 | Unconditional stabilizer upper bounds on the painted rows, their open quotients and all integral histories. Empty and small targets have the stated cycles. The differential is the actual action on the velocity envelope. The diagram stage uses scalar central data only for the diagram, character and initial computations. Lower bounds, the actual central comparison and primitive ideal tests are independent. Job 4892830, request `b9c75b0d52db4d9bb6a49bb03e45f08e`. No registered field paths on the theorem roots. |
| THAY | ab413a6a | 8 | 43 | The terminal support criterion uses all predicted open points of one good filtration of the last action. Equality, agreement on the last full row and the central test are conditional as stated. Zero-orbit equality, including the nonmetaplectic first rows, is unconditional. The next case is #361. Job 4893016, request `0dac17d66f7d4a83bdea176552ade8e2`. No registered field paths on the theorem roots. |
| THAZ | ebfc43bf | 7 | 26 | All admissible one-row paintings, both parity spaces for M, full lifts for every choice of oscillator and every integral realization. No central character or primitive ideal assertion. Rechecked after #334 removed four tower fields from LocalAssumptions in the import chain. Supersedes the development snapshot bcbc4ab9 (job 4893174). Job 4893283, request `a1cf52bd1c1d4c329c3919b690a52f9f`. No registered field paths on the theorem roots. |
| THBA | ed406417 | 13 | 79 | Affine-line polynomiality, interpolation and both tail formulas for the full invariant center. The spectral map, faithfulness and the converse are conditional on simultaneous triangular tests and the stated image containment where required. Includes the general list of actual oscillator rows and all initial centers. The independent elaboration at combinedList also passed. Its catalog still mentions oscillatorModel, duflo and howeClosure. Job 4893547, request `85bf46dceda2467e9c29e5ac781fc4a9`. No registered field paths on the theorem roots. |
| THBB | e49e78ea | 10 | 44 | Two weak actions, the twisted induction of characters conditional on joint tests and containment along the given deletions, and their passage to open quotients. Singleton bounds and nonvanishing at the stated height-two signatures are proved. Equality requires detection, furnished conditionally by the primitive ideal and character arguments. Job 4893639, request `e1c00b380f2d45dcaebe35e013d9785b`. No registered field paths on the theorem roots. |
| THBC | d6da0f36 | 7 | 22 | The coefficient, point and total tests for the chosen projection and the pulled back metric. The head is unconditional at the listed two-row signatures. The isomorphism uses detection, or the specified central and ideal comparisons. The four translations received separate offline checks in 4892674 and 4893123 before the production replay. Rechecked after #351 retired jointHowe and changed the imports of the native actions. Supersedes b8342157, job 4893835. Rechecked on #374 after changes to the ambient comparison, superseding 70835c4d, job 4893947. Job 4894044, request `e81d2d85778a4d928ad4786940acb6ba`. No registered field paths on the theorem roots. |
| THBDE | 585f4c8e | 56 | 240 | Detection from the PBW lower bound for all proper ideals containing the scalar equations on the actual row. One full compact-finite realization supplies every closed layer. The three specified two-row ranges with their sign conditions give the stated special applications. Also both full invariant images in an arbitrary nontrivial CCR representation and on the actual Schwartz space for the quadratic maps. Rechecked the detection targets at the new imports after #365 and #389, superseding 7e9f574f (4894139) and ef851411 (4894289). Job 4894447, request `90eb6ecdcff243dc8535e0df9b8fe602`. No registered field paths on the theorem roots. |
| THBFG | aee15757 | 38 | 156 | Both weak actions, the chart isomorphism, and the two invariant images on every history. Explicit center criterion, flag polynomials and simultaneous transport of the normalized test. Six catalog statements use the closure and Duflo fields through the histories and stages. The other 111 theorems have no registered field path. Job 4894830, request `31068714ffbf48a59fa1e4449581d540`. |
| THBFHI | 982b1324 | 67 | 288 | Joint tests in both orders, indexed centers on all six signatures and parameter transfer on the actual operators. This includes 200 new declarations and a recheck of 88 THBFG roots after #391, changed catalog arguments and the NativeSymbols revision. Of 227 theorems 210 have no registered field paths, 15 use only Duflo through the catalog and two integral applications still reach the 51 internal projections including the transfer field. Both take the reduced list with no transfer rows. Fresh kernel replay with the three standard axioms. Reader and declaration audit of all 11998 modules in step 1249 of 4890764. Job 4895298, request `8bddf5dfbe824256a67467f664f3e35e`. |
| THBJK | 941533ff | 162 | 821 | Removal of the registered Przebinda field, exact full-lift history, the twisted character on each full row, and the comparison with the native cover at every valid signature. Recheck of 530 prior declarations after the registry, realization, AC dependencies and matrix chart changes, with 291 new targets relative to the checked revision. The independent concurrent HWV1 also covers three category definitions. The pending filter reused 28 unchanged declarations. The three checked projections retain their parent types. The named tensor instance is theorem-valued. The field diagnostic at this revision has 554 theorem queries, including reused declarations and excluding projections. Of these 267 have no path, including every one of the 57 native comparison theorems and the three row deductions. The actual stage comparison reaches Duflo. The combined good applications reach the 50 surviving fields. Fresh replay with the three standard axioms. The build and declaration audit passed on 12132 modules in job 4895750. Its Reader found a documentation cycle, corrected in 6e5d5fbc and checked with THBL. Job 4896060, request `685eeaf66bcd4deb9cd64154acda8f7d`. |
| THBL | f112d50c | 8 | 28 | Separation by all complex Verma evaluations for a reductive flag, via leading tests, regular Cartan directions, adjoint differentiation, interpolation and PBW polarization. All 23 theorems and five definitions were freshly replayed with the three standard axioms. Full build, declaration audit and Reader on b2c2c264 in job 4896062 checked 12140 modules, 151018 declarations and 57011 blueprint links by distinct name. Job 4895901, request `9ffa2bc36a38452794684667ce083e45`. No registered field paths on the theorem roots. |
| THBMS | 0dd3d100 | 204 | 1009 | Signed central symmetry, native matrix charts, full and quotient characters, invariant kernel, stable-ideal reduction, conditional 10.8, special membership and zero orbit. Rechecked 745 earlier declarations after changes to the registry, actual groups, histories and AC imports, with 264 additional targets against the integrated ledger. The 718 theorem roots include 441 without field paths, among them every one of the 208 roots in the paper Howe namespace. A further 113 reach only Duflo. The integral application reaches 49 fields. The three projections retained their parent types and the named tensor instance is theorem-valued. General detection still needs #386 and the indicated steps of #368. Job 4897139, request 1b6d078fd6434ca388393365c711ebdd. |
| THBT | a038cf85 | 9 | 25 | Even Weyl ideal, dimension estimate and actual special membership for all first rows. No registered paths on the 24 theorem roots. Job 4897264, request 24b8a06dfe494683916a3b26b680d2f4. Both fresh batches matched the integrated sources with no cached replay or additional axioms. Build, Audit, Reader and field checks passed on tree 66907198e312ea3dd3b0eb1e4ad143931baf99fb in job 4899122. The earlier build in job 4899031 exposed a label on a title line. Splitting those lines restored the Reader check. The integration audit covered 13020 modules, 154878 declarations and 59627 distinct linked declarations. |
| HT107 | 0759a0b76 | 1 | 3 | Published Lemma 10.7, its isomorphism-class version and the exact invariant kernel for nonzero output. Formal Geyser translation and independent candidate verification in jobs 4899358 and 4899365. Fresh production replay in job 4899471, request 3bfb3d743b05415486aa14f40c90ea5b, followed by record job 4899544. No registered paths, cache hits on replay or extra axioms. All three proofs match the reviewed translations in the [Howe attribution table](howe_authors.tsv). The build, Audit, Reader and field checks on tree a4cc24a1c7a576e4ee296e2111c34806f53c7964 passed in job 4899464, with 13021 modules, 154881 declarations and 59630 distinct linked names. General 10.8 still requires the growth estimate. |
| THBU | 66cee0427 | 11 | 66 | The normalized trace on the actual enveloping algebra, its radical, the fixed-center condition and the signed history. Theorems 56, definitions 10. No registered field paths. Fresh job 4897263, request 8df64af0302346098074c68de462423b. |
| THBV | 616293d35 | 11 | 45 | Weyl signs and denominator, regular finite character and Cartan moments on the given matrix flag. Theorems 39, definitions 6. No registered field paths. Fresh job 4897261, request 2aee9db4d9ff4b39868d01a84e2f1d87. Both batches matched the integrated sources and pins with the standard axioms and no replay cache hits. Record job 4899538. Build, Audit, Reader and both field checks on tree c480165a22462fd185bbfa874df207583dd0f1a8 passed in job 4899536 with 13069 modules, 155210 declarations and 59834 distinct linked names. No singular continuation or growth conclusion is used here. |
| TWC | 49c28c6fc | 9 | 61 | The dual Weyl sum, dimension, interpolation, singular alternant and list specializations for [#644](https://github.com/jiajunma/unipotentrepn/issues/644). Reuses THBU and THBV. Formal Geyser handed the three duality identities to Codex after the Kimi draft. Pending 4900457, fresh job 4900547, request 56e96adef21b416cb34b6a3b0046cea0, record 4900647. All 50 theorems and 11 definitions matched the merged sources and pins with standard axioms and no replay cache hits. No registered field paths in the 50 theorem checks. Build, Audit, Reader and field checks with ATV on tree db4e2079db3b85c4482e31139bc2a7001d0b6d10 passed in job 4900854 with 13136 modules, 155878 declarations and 60269 distinct linked names. No pole estimate or lower bound for A-10.8 is asserted. |
| THR | 2c89fc55 | 2 | 7 | After merging the two admissibility arguments, recheck all of ThetaGood and ThetaRadical. The filtration proofs in THA now have the names full_admissible_of_good and full_ascending_of_good. The native full_ascending includes admissibility. THB uses the renamed proofs. Fresh job 4883780, request 0ad90b091aab4ed797a911e52953ec31. |
| I2A | ce4ce03a | 2 | 21 | JAMS 6.3, 6.4, corrected 6.8 and 6.13, and 6.16 on the classical groups. The first radial check was repeated after qualifying a namespace. The final oscillator check uses the corrected weight expansion. |
| I2B | 38ab292c | 1 | 6 | JAMS 7.1 and 7.3 for the block embeddings and the induced integral on completed projective tensors. |
| I2C | f729eddf | 4 | 29 | The linear descent, scalar lift and identification of both radicals by continuous intertwiners in JAMS 7.4. |
| I2D | f729eddf | 2 | 11 | JAMS 7.4 and 7.11 with the corrected ordinary, shifted and smaller-summand tests on those blocks. |
| I2E | 0a16e3e1 | 2 | 8 | JAMS 6.11 with any normalization and general JAMS 6.16 from the Cartan and Iwasawa decompositions at K. |
| I2F | 87757d43 | 7 | 38 | JAMS 6.15 in the conjugate model, admissibility and descent from the Harish-Chandra chain conditions, and comparison with an independently given dual under rapid generation. |
| I2G | 773b5f4a | 3 | 15 | JAMS 6.12, the full coinvariants, exact scope of the closure statement, conjugation on completed tensors and open equivariant projection onto the opposite radical quotient. |
| I2H | 63339719 | 8 | 33 | Smoothness on every one-parameter subgroup by the rank-one formula, the Fréchet and uniform moderate growth conditions and both radical quotients, including categorical descent from two full lifts. |
| I2I | 55a52567 | 3 | 12 | Comparison across all presentations and equivalence to Harish-Chandra length. The corrected bound holds for every extension and exponent. The conditional categorical implication uses only LocalAssumptions.howeClosure. |
| I2J | 5b787600 | 10 | 33 | Algebraic separation, the two descending chain conditions from the opposite ascending conditions, initial spaces, Noetherian polynomial types by null-fibre rotations and finite source generation. |
| I2K | c80cad23 | 13 | 38 | The normalized action on a common polynomial model, finite sums, real axes, compact kernels and Noetherianity for the opposite trace action on both kinds of compact type. |
| I2L | fa114db7 | 12 | 30 | Admissibility and the ascending chain condition on the full lift, closure equivalent to the descending condition and both contragredient integral quotients in corrected JAMS 6.12 without a registered input. |
| I2M | f7c4d56b | 13 | 56 | Uniform Cartan mass estimate, absolute double averages, the diagonal estimate for nonpositive witnesses and the spherical convolution test. The field probe found no registered input in the 45 theorems. |
| I2N | a16e30e7 | 16 | 59 | JAMS 6.15 with the prescribed dual and the same integral as 6.12. [8fea3bce](https://github.com/jiajunma/unipotentrepn/commit/8fea3bce) was checked after integrating the unconditional full-lift proof. The 301 theorem roots in the native integrals chapter have no registered field paths. Job 4884025, request `5b51be22c65c41ae9f00d054a3e37465`. |
| I2O | 4b953a6c | 7 | 16 | A-7.4 and A-7.11. For every compatible realization, the isomorphism (7.7) on the actual scalar quotient agrees with the map on triple tensor representatives. Job 4884233, request `208a3ca401dc4fe9ab6297cc10c2e1a0`. The reader checked 40,129 distinct declarations. Strict coverage and the axiom audit covered 7,965 modules. |
| I2P | 4b953a6c | 8 | 27 | Supplemental evidence cited in the twelve AN rows outside the native integrals chapter. These declarations had no individual replay records. The radial polynomials, general oscillator model, split plane and Gram integral passed job 4884233, request `905ff8c176f74370859930fec7f62222`. No registered field paths were found on the 311 chapter and 33 additional theorem roots. |
| I2Q | 3687ce96 | 13 | 39 | A-7.3, A-7.4 and A-7.11. The second block acts smoothly on (7.5) with moderate growth. Arbitrary continuous unitary twists, both radical quotients and the pairing on representatives give (7.7) in the corrected ranges. Fresh job 4884537, request `a64b2e42196746caac918c3d1058863b`. The reader checked 40,780 declarations. Strict coverage and the axiom audit covered 8,088 modules. The 376 theorem roots gave no paths to the 57 registered fields. From all 485 roots, step 4883508.645 followed references in 14,041 declaration types and 13,351 bodies, including the constructors of reachable inductive types. It found no reference to `BMSZ.LocalAssumptions`. The endpoint and k = 2 tests passed in step 4883508.614. |
| R121 | 3a0de85a | 2 | 11 | Finite test for paper paintings, JAMS 3.2 and 3.4 and Counting 2.10. |
| R122 | 01895a6d | 2 | 13 | Counting 2.23, 2.26 and both parts of 2.28. The packet count is conditional. |
| R123 | 0657d5a7 | 1 | 11 | JAMS 3.9, 3.11, 3.13 and Counting 10.6, 10.7. Exact cells changed by both recolorings. |
| R124 | 6e77ab68 | 1 | 10 | JAMS 12.4 and Counting 2.14, including the actual signed diagrams and unitary groups. |
| R125 | 687e3773 | 3 | 40 | JAMS 6.6 in all six families, including the zero plane and inducing determinant. |
| R126 | 999b5767 | 3 | 29 | JAMS 6.1 and 6.2 on Schwartz space. Rank-one averages, the commutant and extension as continuous linear automorphisms. |
| R127 | 60db355d | 4 | 31 | JAMS 6.1. Smoothness, growth, model existence and transport of the vacuum. The general classification is a definition of the claim. |
| R128 | be4d680b | 4 | 31 | JAMS 6.1. Convergence of Weyl averages, covariance, Fourier inversion and the dense intertwiner in any model. |
| R129 | e5e4a3a9 | 4 | 37 | JAMS 6.1. Extension of test functionals, rapid decay, a continuous inverse and smooth Stone–von Neumann in every dimension. |
| R130 | c8e286f0 | 6 | 52 | JAMS 6.2. Joint smoothness in all finite products of one-parameter subgroups, semidirect product and unique normalized extension on any model. |
| R131 | 70a330c2 | 5 | 16 | JAMS A.5(b). Diagonal factors, the kernel form orbit, and independence of the complement. |
| R132 | fcd750a0 | 6 | 26 | JAMS A.5. The sharp saturation in the real fibre, exceptional centralizer transport and the explicit stabilizer. |
| R133 | 19105f06 | 7 | 40 | JAMS A.4(a,b). Real leading orbits, open projection, density, transitivity and intersection with each slice. |
| R134 | 4999725c | 8 | 25 | JAMS A.6. Extension by zero, the quotient equivalence on kernel forms, surjectivity and (A.9). |
| R135 | b6515774 | 10 | 60 | JAMS A.4(c). Form and real structure on the radical quotient, adjoint sections, explicit centralizer lifts and descent. |
| R136 | 1c25730c | 5 | 27 | JAMS A.4(c). Regularity and realization in the radical quotient and the equivalence of actual orbit sets. |
| R137 | 26086d18 | 6 | 25 | JAMS A.7. Every permitted choice, including the slice, and both directions of the orbit correspondence. Index on the resulting representatives. |
| R138 | c3209719 | 5 | 46 | JAMS §4. Exact equivalence of polynomial descent data and full stabilizer representations. The comparison with algebraic bundles on the variety is separate. |
| R139 | 5b7ff4fe | 5 | 45 | JAMS §4. Ordered integral and complex classes of equivariant descent data, ranks, actual covers and their full stabilizers. |
| R140 | c7b1f7f3 | 4 | 15 | Generic lifting over a minimal component, specialization of all equations with a nonzero constraint and uniform open conditions. |
| R141 | 7c610830 | 5 | 16 | Rational solutions in the Galois conjugate system, simultaneous denominators and the span of polynomial sections. |
| R142 | bbd23bdb | 5 | 16 | A polynomial matrix trivializes the cocycle at every lift of a generic point, including rank zero. |
| R143 | e0e97fce | 9 | 27 | Tensor coordinates, simultaneous specialization on triples, compatible polynomial sections and a frame over a nonempty open. |
| R144 | 01fc3324 | 4 | 10 | Equivalent closed-fibre fractions descend with a common base denominator over a nonempty open of a prescribed component. |
| R145 | 60acd228 | 9 | 51 | Coordinate products, orbit algebras with a parameter group, regular germs and polynomiality on affine sets. |
| R146 | ba5f786b | 13 | 50 | Simultaneous matrix coefficients, generation in stabilizer subspaces and regularity of invariant functions at every lift with parameters. |
| R147 | 7d4b31e9 | 9 | 46 | Characters, coordinates and closed stabilizers. The build and reader used these sources with e91c0445. |
| R148 | c09dbecd | 7 | 34 | Classical group points on both sheets, orbit algebra and stabilizer polynomials. The build and reader used these sources with 60676187. |
| R149 | f11a78cf | 7 | 43 | The intrinsic chart criterion and regular trivialization in both directions. The build and reader used these sources with 9110beda. |
| R150 | 3aa0dca7 | 10 | 51 | Equivariant associated bundles in local frames and the two actions. The build and reader used these sources with f11a78cf. |
| R151 | d1878395 | 8 | 58 | Exact equivalence for morphisms, equivariant trivialization and short exact sequences. The build and reader used these sources with 8b0c8168. |
| R152 | f69a05ec | 6 | 42 | Ordered integral and complex isomorphisms and both positive cones in (4.9). The build and reader used these sources with 99ffa032. |
| R153 | 1726b7b2 | 7 | 33 | Classical orbit classes and the exact transfer criterion for the maps of #56. The build and reader used these sources with b5113bd9. |
| R154 | 4bbf733d | 6 | 25 | Detection of irreducibility and the genuine kernel action. The build and reader used these sources with d0d4d2b5. |
| R155 | 7b8dbc8a | 8 | 30 | Lifted stabilizer curves, the derivative of the square and the bundle criterion in Definition 4.2. The build and reader used these sources with 43a0a5ba. |
| R156 | 02f5390e | 5 | 29 | The orbit lines, their integral classes and their independence over the complex numbers. The build and reader used these sources with eb146f06. |
| R157 | b3f5ec79 | 7 | 32 | Vacuum twist and descent to the matrix stabilizer. Classification on classical nilpotent orbits, with 02f5390e for the build and reader. |
| R158 | aa322f13 | 7 | 36 | The bijection (4.8) and the admissible monoids for all six families. The build and reader used these sources with 5452b4bc. |
| R159 | 66445dbd | 7 | 44 | Geometric markings in (9.16), recovery of all multiplicities and equality in both free modules. The build and reader used these sources with 60974113. |
| R160 | f49c47d1 | 8 | 25 | Lemma 8.23 on the actual joint quotient and the kernel test in (4.18). The build and reader used these sources with 52d69dac. |
| R161 | e592d898 | 6 | 26 | Preservation of the cone of admissible lines, canonical map and orbit ranks. The build and reader used these sources with 0c5213ca. |
| R162 | 3ecc8dd2 | 8 | 14 | Incidence, the two character tests and the ordinary entries for Proposition 9.4. The build and reader used these sources with d1d3647b. |
| R163 | dfa97194 | 6 | 19 | Quaternionic entries and the induced map on the free groups of admissible data. The build and reader used these sources with da8a45f8. |
| R164 | 83823d36 | 6 | 21 | Proposition 9.4 as an equality of integral homomorphisms at fixed signatures and shapes. The build and reader used these sources with 6cc1f771. |
| R165 | 0fe7a8ac | 6 | 23 | Both determinant characters on geometric data and (9.23), before and after the lift. The build and reader used these sources with 6c8edf62. The replay uses the recorded commit. All 4,164 inputs match that revision, before 6fe6ec2d moved OnSlice. |
| R166 | eccb5886 | 6 | 23 | Change of vacuum in (4.22). The equivalence preserves the action, labels and signs on all virtual sums. The build and reader used these sources with e5f3f8d0. |
| R167 | 21729a14 | 8 | 31 | Fixed classical covers and both vacuum characters for all six pairs, followed by Proposition 9.4 at a good lift. The build and reader used these sources with 8203f45f. |
| R168 | 0ca1934a | 5 | 25 | JAMS p. 29, initial geometric lines and their marks in (4.22), including the determinant and the rank-zero metaplectic character. Build and reader base 090a06f3. |
| R169 | fffb2d48 | 7 | 33 | All six extended painting families, including the zero-rank step for the nonempty input [1], the BV columns, signatures and full marked recursion. Build and reader base 621dac8b. |
| R170 | 57d97122 | 8 | 53 | Existence and uniqueness in (4.22), both determinant flags, equality with the marked program and Corollary 8.24 on the geometric group. Build and reader base fffb2d48. |
| R171 | bdcb1049 | 5 | 30 | Proposition 4.10 on actual pairwise disjoint matrix orbits, comparison with the stabilizer class and the weak cycle. Build and reader base db617656. |
| R172 | 19ca57f5 | 6 | 40 | The outer determinant and label expansion on a fixed form, and their readings for a supplied analytic packet. Build and reader base cab4151a. |
| R173 | 9c7447d0 | 6 | 26 | Quasi-distinguished labels, both domains of Proposition 4.11 and the cardinality of (4.8), including empty fibres. Build and reader base 9fb25a40. |
| R174 | 2aa8b6ca | 6 | 27 | Propositions 4.12 and 4.13 on geometric cycles and on the original labels. Full signed descent with the [1] exception in (3.10). Build and reader base 94dbab1e. |
| R175 | 19261232 | 7 | 27 | The rank test over the integers and on the full complex interval of (4.9), and the rank bound on every effective class for each incident target. Build and reader base 04692e87. |
| R176 | 78587c51 | 6 | 20 | The second kernel, the inverse vacuum on the intermediate cover and equality of the selected ranks for all virtual source classes. Build and reader base 0f0d63c6. |
| R177 | 84a0eb5b | 4 | 16 | Second signed targets at the doubled signature for the ordinary, metaplectic and quaternionic families, including the one-row cut. Build and reader base 5a433439. |
| R178 | c828e9c4 | 4 | 9 | Regular incidence with terminal zeros, second targets, uniqueness of the intermediate orbit, and surjectivity for one of the joint maps. Build and reader base a4f52ba4. |
| R179 | 89b4efef | 4 | 14 | Invariance under terminal zeros, existence and uniqueness for the second lift, and JAMS Lemma 10.4 for all effective classes in (4.9). Build and reader base c29daf85. |
| R180 | f279f880 | 4 | 8 | The actual covers of the doubled signatures and the finite comparison from the two chains and the weak sum. Build and reader base 06b8ce2f. |
| R181 | 095764b1 | 4 | 19 | The good-parity central extensions, the full and special orbit and the consequences of the PBW variety identification. Build and reader base 054d9be6 with the BVDual import. |
| R182 | 2cdd77d7 | 4 | 21 | The two duality statements, PBW trace comparison, application to the stable core and specialization to good parity. Build and reader base c8e96d6b. The assertions are recorded in #222 and #223. |
| R183 | 0acc78df | 4 | 18 | Lemma 4.6 for the registered data, the chosen catalog ideal and the conditional boundedness test. The field paths on 4888895.35 use Duflo and the two duality fields. The change to LocalAssumptions required rebuilding the downstream library at dfd9b261 with a larger local elaboration budget for out_wall. |
| R184 | 478cd3da | 6 | 23 | The common good filtration of compact finite vectors and the vanishing of all extra degree-one symbols. Arbitrary commuting second factors and product presentations with a kernel are allowed. |
| R185 | feac2632 | 12 | 54 | Transport of the prime support, all ideal layers and point fibres. The zero section gives the same weak cycle for the actual assignment, including both determinant choices. This finishes the source calculation in #241. |
| R186 | 829de07c | 8 | 21 | The equality of the two saturations, all-prime bound and conditional Proposition 9.5. On 4888895.151 the only named fields in proposition_9_5 were familySchmidVilonen and topWavefront. The support inclusion is an explicit hypothesis. |
| R187 | 80240a1e | 5 | 14 | Application of Proposition 9.5 to the actual doubling flag. The marked class belongs to its fibre, part (b) uses the actual determinant twist and all four weak identities hold under the support and character inputs. The two registered fields are `familySchmidVilonen` and `topWavefront`. |
| R188 | 62e8b44e | 5 | 11 | Normalized charts of (7.21), transfer on every realization, the weak sum with arbitrary source multiplicities and the measured marked case. The only registered fields in the theorem probes were `familySchmidVilonen` and `topWavefront`. The support inclusion is explicit. Fresh job 4891037, request `d1066d41131c441a9ebac1516a45a825`. |
| R189 | 4030c09a | 7 | 15 | The actual Levi action, normalized traces, orbit equation, weak sums and marked output for (7.21). The theorem probes use `familySchmidVilonen`, `asymptotics`, `kernelExpansion` and `nuclearTrace`. The support inclusion remains explicit. Fresh 4891227 / `c3c14673533c4d08ac165df24c35f9c7`. The reader fix in 3cb98ce1 restored an omitted inclusion in the main file, affecting the R184–R188 chapter index. Step 4890764.46 indexed all 138 declarations of R184–R189. Proof sources and earlier kernel receipts were unchanged. |
| R190 | 051e31c6 | 6 | 15 | The actual good filtration gives compact admissibility. The finite rank trace identity on both groups, local integrability and the two single limits with common coordinates give the top equation. The weak sum also uses the explicit support inclusion and bounded Schmid–Vilonen. All 11 theorems have no registration class or field paths. This covers the implication in #289. Fresh 4891633 / `c03491446d4b40b7a3a718fcbb6c01e0`. |
| R191 | da610ce4 | 9 | 22 | A visible residual orbit and the two-shape support estimate imply the full inclusion. Only the estimate is required for the regular transfer and measured weak sum, even when the top class vanishes. Explicit assumptions include the frame bound, two characters, separate limits and bounded Schmid–Vilonen. All 20 theorems are free of registration fields. Fresh 4891695 / `e8fd317cfeb24d51a43f87ac1c269bc8`. |
| R192 | e15e0a83 | 9 | 24 | Intrinsic image traces, independence of the probe family, vector convolution and the exact equivalence on actual Levi and section charts. No registration fields. The existence and trace values of Harish-Chandra densities remain external in #290. Fresh 4891800 / `3835921439194bc487e2223ad7f10c47`. |
| R193 | 11993ac2 | 7 | 18 | Strictly positive real and integer weights recover both full comparisons in (10.3)–(10.7) given the upper bounds and one scalar lower estimate. Fresh 4891896 / `6d0b270ec0b64758ab691bd562ea97ca`. |
| R194 | fe86dfff | 14 | 14 | On the chosen normalized sections the weighted lower estimate is necessary and sufficient for the genuine marked outputs, given the weak readings. The proof includes the smaller quotient and the ordinary sum. Fresh 4892277 / `f1d947a156964cd4b70638f90c69185a`. |
| R195 | 97158275 | 13 | 15 | In the dense rows a compact finite lift transports the doubled orbit bound to each normalized section. The scalar criterion uses generic fibre lengths of arbitrary good filtrations, with no target support hypothesis. Fresh 4892483 / `bb2b58ed06cc4be6af23e39453a3402b`. |
| R196 | 7d1eaaff | 8 | 13 | At a point missed by a finite graded quotient both composites of the retraction are multiplication by one at that point. This preserves every layer rank. Apply the exact filtration sequence and strict smaller rank gap to the C* open weights. Fresh 4892664 / `7f80fd61f3284634a2d42dc7be9135d0`. |
| R197 | 6847a506 | 11 | 11 | The closed image of the iterated quotients has their weak reading. Its cokernel is a quotient of the two smaller lifts. In all rows a single positive weighted inequality on generic lengths is equivalent to the marked output assertion. Fresh 4892786 / `01caa53b306d4666b3ca35ae1198e664`. |
| R198 | 228c14df | 5 | 16 | The two sharp rank bounds force the level conditions. No boundary middle occurs and the ordinary flag is unique. The exceptional levels have a symmetric two-dimensional gap. Fresh 4892868 / `38e52c4e0aef4f79a3192c1f6f520aa5`. |
| R199 | dbe10ce5 | 8 | 17 | The exceptional level form is nondegenerate modulo the lower level. There are exactly two null lines. Count the actual flags from the open-intersection definition (9.33), including the zero middle and the four-dimensional example. Fresh 4892949 / `c04254cc73484d889f7b512000f53478`. |
| R200 | e67c87b7 | 6 | 20 | The normalized Cartan action preserves the incidence. On a symmetric exceptional primitive plane with multiplier one it moves either null direction exactly when the two bottom signs both occur. Fresh 4893058 / `3daf1d6009474a10b3c4ed921f4bacf7`. |
| R201 | 4a50fb47 | 5 | 16 | For all six rows compute the fixed choices in the central fibre from the dimensions in (9.8). Compare with the signed induction coefficient including the corrected negative odd case of (9.37). No assumption about local lengths. Fresh 4893092 / `7be86c0c26b540a295112738b1cce6eb`. |
| R202 | 30ac4fe9 | 8 | 19 | At fixed matrix the dual-number middle minors, infinitesimal isotropy and orthogonality force zero Grassmannian velocity. This proves the vertical tangent assertion in G6, including the rank-zero middle. Fresh 4893188 / `32437e4f08954613a38a1ca44aaf5e28`. |
| R203 | 0a79c1ef | 9 | 24 | The dual-number equations for all powers characterize commutator directions, both in the full isometry Lie algebra and in its two Cartan summands. The proof constructs the infinitesimal conjugation from the lifted Jordan generators. Fresh 4893411 / `1387abbc0ae945d0955faac328ea467f`. |
| R204 | 2fca09f2 | 9 | 26 | The actual middle minors imply all ambient power rank equations. Skew adjunction removes the last direction of the exceptional quotient. The parameter and the infinitesimal stabilizer give all fixed-frame velocities. Fresh 4893475 / `d0f256b32ba44892adbd3dc3b7c25f5b`. |
| R205 | 2bbd972a | 7 | 22 | The original linearized equations in independent plane and perpendicular frames agree with the isometric-frame equations. The projection and scalar give every tangent triple uniquely. Fresh 4893542 / `b873f7cbd4b0450a861fc14c6f5407fc`. |
| R206 | 046778a3 | 8 | 24 | For an arbitrary skew parameter direction at an isotropic flag, construct a regular frame for the negative eigenspaces near zero. The stabilized filtration gives the full dimension at zero and polynomial minors give uniqueness of the limit. Fresh 4893629 / `a776f5503d0f4f7c992386ce2a4d237d`. |
| R207 | ddd6f9dc | 8 | 22 | Prove the opposite negative limit and the stable-flag coefficient along all parameter pencils by the first two relations, the gap pairing and the normalized Cartan involution. Fresh 4893684 / `1b95c824f66e42ea8f1b3978cde52989`. |
| R208 | de699bd3 | 10 | 16 | For a rational point of a complete Noetherian algebra prove the formal coordinate criterion using dual-number points, Nakayama, adic lifting and the stabilized kernels of iterates. Apply it to finite-variable power series with algebraic identification of the point ideal. Fresh 4893826 / `6f08c93b59d947ce8f2c189944004ee4`. |
| R209 | 3b1a0313 | 7 | 19 | Construct a graph isomorphism for the quotient of formal series by a set of equations, under separation of dual-number points and a formal solution with injective linear part. Specialize to polynomial tuples evaluated on the actual equations. Fresh 4893916 / `31f5eab329d74e719a7358fc8e91d618`. |
| R210 | 3a9d6a20 | 12 | 24 | Show the comparisons modulo all powers descend through a quotient, and pass to the inverse limit with the given structural maps. Apply this to completion at the point of polynomial equations and prove the completed coordinate theorem of #401. Fresh 4893965 / `a45e6b1311d54f87917fdb02244892fe`. |
| R211 | f0793b5f | 9 | 37 | Construct the affine chart at an arbitrary plane, normalize frames, identify the inverse and perpendicular shears, and transfer the entire rank incidence to determinants on fixed spaces. Fresh 4894048 / `b4e70363642d4265aaf3dd6ca58eb2a0`. |
| R212 | e8c338d9 | 7 | 35 | Prove the product rule, all dual minor tests and the decoding of projected coordinates directly on the vanishing ideal. Fresh 4894127 / `c8416cf5e0454ebca0133f2941c85579`. |
| R213 | 748f0070 | 4 | 14 | Recover every tangent equation from the graph incidence ideal and prove separation by any orbit projection together with the parameter. Fresh 4894187 / `d0809075e60a464494a1c6bb643c2eb6`. |
| R214 | 742a84b8 | 7 | 31 | Expand regular maps into formal solutions of all equations and derive the completed chart from the projected first variation. Fresh 4894225 / `172f3188e20540afb15a308443897a49`. |
| R215 | 758bc950 | 8 | 41 | Derive regularity of operator inversion at every unit and compute the first variation, including the sign at the identity. Fresh 4894296 / `a00865fc02af495b9e75668fa3de28cb`. |
| R216 | 52c7bc48 | 7 | 30 | Lift the orbit parameters, prove the Cayley motion is isometric, and compute its injective projected first variation. Fresh 4894348 / `92e1057dff0247a9a7906e7ff8b6bde3`. |
| R217 | f147e74d | 9 | 28 | Normalize the moving plane and identify every completed incidence chart with the projected power series ring. The scalar class is exactly the variable of order one. Fresh 4894418 / `8fd17db00c8742b0bfaa695e038fca43`. |
| R218 | b3e24edb | 7 | 22 | Split completion over the fibre of a finite type algebra into the point completions using cofinal powers and the Chinese remainder theorem. Reuse OA8 for closed points. Fresh 4894508 / `e54307e63d3b4d5c97f4d888cdd339b7`. |
| R219 | bc2dfe4f | 6 | 17 | Embed the completed image of a finite inclusion with a finite geometric fibre into its point completions and transfer the power bound from surjectivity after localization. Fresh 4894528 / `c67035ba25d84b51a64d1bc6b185b7ed`. |
| R220 | 6ec346d9 | 7 | 19 | Prove the distinct minimal primes, individual quotient maps and common finite power series coordinates of a completed finite inclusion with common branch variables (#448). Fresh 4894641 / `41624bb6df4d40a6abfcc4546e43af37`. |
| R221 | 0f6bb384 | 7 | 16 | Prove a single principal open avoiding infinity with a module-finite affine chart from the radical condition at the vertex (#455). Fresh 4894802 / `8020f184ec4142b690b96b3e5bcf56f5`. |
| R222 | 2e225a87 | 6 | 19 | Derive the finite chart criterion from hyperplane avoidance at geometric points and separate the empty projective fibres over a finite type algebra (#465). Fresh 4894884 / `0cd7bef569bf4f3fa8d481c725617e46`. |
| R223 | 01b0ab5b | 7 | 32 | Construct the Plücker tensor, recover the normalized plane by biduality, and prove the change of bracket and injectivity criteria (#470). Fresh 4894953 / `42923407454c436f8cdc220b742b93f6`. |
| R224 | 3f4a2d51 | 4 | 12 | Prove that the affine incidence is closed by its ordinary polynomials, and specialize the middle ranks and a regular moving plane (#475). Fresh 4894983 / `40379c4e28b74edba535747e31f684d2`. |
| R225 | 93bfd638 | 12 | 45 | Prove closedness of the actual eigenflag cone and the full projection, with the zero tensor removed from geometric fibres (#476). Fresh 4895066 / `c191918c06ef42cfbc8acff21f294a36`. |
| R226 | 6cca9c8e | 11 | 25 | Identify the actual central fibre, obtain the maximum ranks at arbitrary insertion depth and apply the flag count in its positive three-column range (#485). Fresh 4895319 / `210ffe2d53bd4f909cf683ae2770dfa5`. |
| R227 | eef354ed | 8 | 26 | Normalize every top flag in one common chart and obtain a finite morphism on a neighbourhood of the centre (#489). Fresh 4895430 / `ed770c2e4a264960a638865455efaf62`. |
| R228 | 322f9ca8 | 6 | 21 | Recover the normalized plane by polynomial numerators and a nonvanishing base denominator at each point with nonzero scalar (#505). Fresh 4895500 / `547da6f5e3c14ab68c9eabc8344e3a6f`. |
| R229 | aaee5d23 | 6 | 19 | Clear denominators on the product of the separating open and the punctured scalar line and prove surjectivity there (#507). Fresh 4895548 / `ada866e6d4814446b2a7c94aeb2580a4`. |
| R230 | b0e08b0d | 7 | 27 | Identify the finite inclusion from the reduced projected image to the normalized slice and the isomorphism on the scalar open (#514). Fresh 4895633 / `65b8e6d8c19e4be2942901fb120b2f05`. |
| R231 | 87166271 | 8 | 25 | Index every complex character over the origin of the reduced image by the actual central planes and compare evaluations on all polynomials (#523). Fresh 4895726 / `55a8bddac0ad4125b462a0063e025625`. |
| R232 | 681dcbf7 | 9 | 33 | Construct the polynomial equivalence of the normalized tensor slice and the graph chart at a chosen flag (#526). Fresh 4895798 / `636a6c17a10a4f47b39bfd526093af37`. |
| R233 | 33eda097 | 7 | 15 | Identify the two reduced coordinate rings, their distinguished ideals and all base polynomial classes (#528). Fresh 4895877 / `bd775c67906b4462984e30c9097f8a23`. |
| R234 | 4b08a52b | 3 | 5 | Identify completions under a chart isomorphism and restriction to any multiplicative system avoiding the point ideal (#540). Fresh 4895936 / `a64b72ad9d3b427ba95935ca06461cf8`. |
| R235 | c9ca06cb | 5 | 9 | Compute the completed localized incidence at each actual character with one common orbit projection and the original scalar of order one (#546). Fresh 4896049 / `453ee485bf644c1e9109caeb62f87eda`. |
| R236 | fe070261 | 7 | 13 | Derive the completed union of graphs and count the minimal primes at a positive top insertion from the actual rank hypotheses (#554). Fresh 4896179 / `667fef647b04418bb5acca51fb891172`. |
| R237 | 0e9c1383 | 3 | 6 | Improve congruences by the cotangent test and prove equality in a separated target, including the density argument at a completion (#566). Fresh 4896253 / `821e5938146a4e08a2bf851a579895a4`. |
| R238 | b25dd479 | 5 | 11 | Deduce tangent separation for the reduced central variety by differentiating the actual matrix power minors at arbitrary insertion depth (#570). Fresh 4896310 / `f5daf97ae6bd4ae1a755cb7935b30125`. |
| R239 | cf857704 | 3 | 7 | Prove equality on all completed classes for pointed maps to a reduced separated target that agree on the orbit coordinates and kill the scalar (#578). Fresh 4896340 / `2d0864be00004e2b978139ebd8520175`. |
| R240 | 73813cbe | 3 | 10 | Identify the prime kernel of setting the scalar to zero and prove congruence of all geometric branches on arbitrary completed classes (#582). Fresh 4896409 / `ea2f89a37c35488bb488fbcaeddbef3b`. |
| R241 | f908a360 | 4 | 7 | Compute the contraction radical, its uniform exponent and the common quotient algebra of the actual completed special fibre for positive top insertions (#588). Fresh 4896471 / `437cf2066f6c4e3385470a6151433440`. |
| R242 | b29f6a5a | 3 | 7 | Use the two composites of bounded lattice inclusions to prove equality of localized lengths modulo the scalar, including infinite lengths (#594). Fresh 4896512 / `ee2dbfaa4f5144788a63d2af67f0daf4`. |
| R243 | 31ea541d | 7 | 10 | Compute the generic length of the full scalar fibre at a top matrix, equal to two precisely for the two exceptional positive insertions and one otherwise (#604). Fresh 4896596 / `7b1ea46940be4d44ab4a24174bee4094`. |
| R244 | 071b6566 | 7 | 18 | Identify the empty insertion with the actual scalar line, compute its length, and prove the uniform complex formula for all k at least the second middle column (#609). Fresh 4896705 / `d0c1b5c9c78549159caaa1a60cde1adf`. |
| R245 | 32c5e40e | 5 | 22 | Prove invariance of the full complex eigenflag image under minus the Cartan involution at fixed scalar, preserving all residual ranks (#616). Fresh 4896823 / `96c91c8b70944f77a61251c5bcf60c1a`. |
| R246 | 014ed3aa | 5 | 14 | Lift the Cartan substitution to the full completed image and prove scalar preservation and the induced permutation on all its minimal primes (#619). Fresh 4896870 / `da8a756a49c64dccaa538dd6c2b05c21`. |
| R247 | 6d9bc518d | 6 | 20 | Attach each actual pencil to a unique completed component and compute the contracted prime of the transformed line (#620). Fresh 4896966 / `4ed575e0166c49d697a7abef5edfdb77`. |
| R248 | b8f58080a | 5 | 6 | Show that equal scalar velocities on the same graph force an orbit tangent difference, using a projection chosen to kill any transverse difference (#639). Fresh 4897017 / `f94276a137314ff882dadc02b7c9e604`. |
| R249 | 5b270da40 | 5 | 12 | Separate actual pencils on different planes and opposite matrix velocities in the exceptional cases by the first variation of the power at the insertion position (#643). Fresh 4897102 / `22ec6b180d274f08a81110f34f412c19`. |
| R250 | c6c750b7f | 4 | 8 | Label every completed branch by all scalar pencils over a single central plane and prove the reversed direction selects the opposite label (#647). Fresh 4897182 / `0a137a3e66044754ba2387b914e0d186`. |
| ACPI1 | e155cba56 | 4 | 9 | Identify the action on completed minimal primes with the Cartan action on bottom planes and count its fixed indices (#648). Fresh 4902707 / `28b604a807394f36b437591c755587e0`. |
| ACPI2 | 70536e7ed | 7 | 15 | Construct equivariant tangent coordinates and the signed common section with the original scalar (#654). Fresh 4902847 / `87acb3bdaea6407eb0a5858638e2b129`. |
| ACPI3 | 84ed5adbb | 2 | 14 | Define the difference ideal and the substitution negating the negative coordinates (#666). Fresh 4902987 / `041e7c43054c4765a7218ef98ca4e8a7`. |
| ACPI4 | 69a28614d | 16 | 20 | Identify the signed power series quotient and compare fixed products after scalar localization, including the empty product (#665, #666). Fresh 4903287 / `2a2669ce4baa4df4b8f88cd4f38c3d49`. |
| ACPI5 | d7878b065 | 8 | 11 | Compute the graph action on minimal primes and the common section. Identify the difference ideal with the original linear Cartan equations (#668, #667). Fresh 4903465 / `2e253aba24c24bd0a4f7d8489c3741f0`. |
| ACPI6 | 0ee73c9a7 | 12 | 21 | Identify the punctured product, saturate the Cartan equations, and compute the geometric lengths and their agreement with each signed multiplier (#667, #669). The module comparison remains. Fresh 4903603 / `61deae2b79e9451eb87a89d88f4deff9`. |
| ACPI7 | 0ee73c9a7 | 4 | 6 | Compute the localized length of the scalar quotient for an injective map to free branch modules containing a scalar power of the product (#670). Obtaining ranks from induction remains. Fresh 4903603 / `2d1bab498bd14457ab0c907568938842`. |
| ACPI8 | 1b3e25f46 | 2 | 3 | Apply RS44 on the algebra generated by the scaled operators on a graded embedded compact lattice, retaining the coordinate actions, support criterion and both cycle conventions (#671). Fresh 4904295 / `dcde2defe48447d99b0e08ad8e8621b7`. |
| ACPI9 | 7c81a83d0 | 12 | 32 | Construct Laurent coefficients, projections, finite clearing and the evaluation on the full local fibre. Derive finite translation spans and homogeneous spanning (#672). Fresh 4904295 / `55a0dbdd2f064ffdbffd09d39a44e372`. |
| ACPI10 | b8375d4b4 | 6 | 6 | Prove the saturated kernel and unit surjectivity on split blocks. Apply ACPI8 to the lattice constructed from a finite symbol in [cycle_of_symbol](../../CombUnipotent/LeviExtension/CycleOfSymbol.lean) (#672, #335). The normalized action, compact realization and symbol comparison remain. Fresh 4904295 / `257b80208e0d4f6a9da37d1541bf0d85`. |
| ACPI11 | 4e6603941 | 5 | 5 | Lift a prescribed basis modulo a regular scalar in the Jacobson radical and compute the dimension after any map to a field (#674). Fresh 4904295 / `3e7ca601f7434ca5858a562e22d52d7a`. |
| ACPI12 | 57b217ea5 | 5 | 7 | Split the actual short exact sequences of the orbit powers and sum the free layer ranks before taking the fibre (#675). Local freeness and the geometric layer comparisons remain. Fresh 4904678 / `9eabc94ee6d94ae1a3623ff5b553c8c8`. |
| ACPI13 | d79045435 | 10 | 15 | Project a finite product action to its individual graph quotients. Prove the scalar action and sum their dimensions on the actual tensor module (#678). Fresh 4905182 / `a4082f5d8e1646279047de7c0dea8c85`. |
| ACPI14 | ebece2315 | 9 | 10 | Prove the kernel by shifted rows and derive finite generation of the image from the two effective symbol entries. Apply to the local comparison (#679). Fresh 4905182 / `3505ca8e0c7e4314a8651d0c3abb0c26`. |
| ACPI15 | 0599bc06a | 11 | 13 | After a field restriction with nonzero scalar, split the completed Cartan quotient and retain all graph evaluations. Allow nonflat restriction and no fixed primes (#682). Fresh 4905508 / `09cf52c2c0754d5d82c586acc3fa9db3`. |
| ACPI16 | e0e410539 | 20 | 25 | Detect shifted degrees on the local line and prove the scaled bracket, covariance and compact divisibility by simultaneous weak differentiation. Apply to [cycle_of_line_actions](../../CombUnipotent/LeviExtension/CycleOfLineActions.lean) (#683). The local model and regular symbol still need realization. Fresh 4905668 / `cd124469e4bb41b7a63ac2b79c58483b`. |
| ACPI17 | 93e897547 | 11 | 16 | Compute the transverse dimension using the actual scalar quotient, regularity and freeness of its successive orbit layers (#685). The geometric layer hypotheses and graph fibre comparisons remain open. Fresh 4905668 / `868e406bf0f44d95a006972c2bfce1c4`. |
| ACPI18 | 54c585047 | 14 | 18 | From the total degree on polynomial tensors and an affine derivative derive reconstruction, compact commutation and both degree shifts. Apply [cycle_of_affine_family](../../CombUnipotent/LeviExtension/CycleOfAffineFamily.lean) at the local family (#686). The actual embedding, shift rows and symbol data remain. Fresh 4905994 / `ba6bd12712624b82bec004d3b3b1273d`. |
| ACPI19 | 6fe56b368 | 9 | 12 | Identify each quotient by the complementary projector with the [tensor fibre](../../CombUnipotent/Orbit/Eigenflag/GraphTensorEquiv.lean) along the corresponding evaluation and sum the dimensions (#690). The completed geometric module and identification with source sections remain. Fresh 4905994 / `381d8b276a12403da4c784cfd9a9daae`. |
| ACPI20 | 80eeceea0 | 9 | 10 | Identify the [completed fibre with evaluation after localization](../../CombUnipotent/Orbit/Eigenflag/CompletedPuncturedFibre.lean), including the inverse on fractions and rank preservation (#710). The scalar restriction, Cartan module and regular covariant comparison for induction remain. Fresh 4906275 / `e424ebc6878c4dc9b2f370e6d29b06a1`. |
| ACPI21 | 4d526786d | 8 | 9 | Sum the [localized affine dimensions at the actual signed point](../../CombUnipotent/Orbit/Eigenflag/SignedAffineLength.lean) over exactly the fixed primes, assuming scalar regularity and free nilpotent layers (#752). The lattice and residual coefficient comparisons for induction remain. Fresh 4907465 / `330c1718c5594767ba7d3545b83b204e`. |
| ACPI22 | 4d526786d | 15 | 16 | Compute the [kernel of evaluation](../../CombUnipotent/LeviExtension/CovariantKernel.lean) on the full regular covariant module by left translates and compact averaging (#791). This does not assume surjectivity or regularity of the right action. Fresh 4907465 / `65f22d25e431419bbb5589a983f3eba8`. |
| ACPI23 | add3ebf7d | 27 | 28 | [Extend regular covariance](../../CombUnipotent/LeviExtension/LeviCovariance.lean) by weighted translates and identify the [full evaluation quotient](../../CombUnipotent/LeviExtension/CovariantFibreEquiv.lean) for locally regular actions (#795, #791, #792). Includes the point generators, stabilizer formula and intertwiners. Extension to geometric points is tracked by #793. Fresh 4907774 / `004b573d850749888c5af175f2901ce0`. |
| ACPI24 | 70dd8b0a1 | 5 | 5 | [Geometric evaluation at one](../../CombUnipotent/LeviExtension/GeometricEvaluation.lean) for regular covariants on the actual cover. The kernel is the sum of the images of the extended entry differences (#796). Fresh 4908282 / `b50df2a13a2d40e78bc461c6cf38db9c`. |
| ACPI25 | 63ad5719d | 16 | 16 | [Realize regular vector functions as tensors](../../CombUnipotent/LeviExtension/TensorFunctionsRange.lean) and prove regularity of translated families for arbitrary coefficient dimension (#797). Fresh 4908282 / `5972a6103f5b4aa49b67b9ce6c5284c4`. |
| ACPI26 | deb048ac3 | 10 | 10 | [Evaluate regular operators on variable vectors](../../CombUnipotent/LeviExtension/RegularOperatorAction.lean) and [descend translations to the covariant subspace](../../CombUnipotent/LeviExtension/CovariantTranslateRegular.lean) (#797). Fresh 4908413 / `ba24f780636e4684a464864a1fd58757`. |
| ACPI27 | d8eb23f4c | 10 | 10 | [Specialize composition](../../CombUnipotent/LeviExtension/RegularOperatorCompose.lean), both cancellations and [evaluation at one after translation](../../CombUnipotent/LeviExtension/RegularTranslateAt.lean) (#797). Fresh 4908413 / `a3841afc18f84db9908faa96de46bda2`. |
| ACPI28 | eff408cf3 | 9 | 9 | [Construct geometric translation](../../CombUnipotent/LeviExtension/GeometricTranslation.lean) and the [evaluation quotient](../../CombUnipotent/LeviExtension/GeometricEvaluationQuotient.lean) at a character of the cover ring. The quotient assumes a locally regular representation on an intermediate subgroup. The total matrix relations and the residual comparison remain in #798, #799 and #793. Fresh 4908413 / `46d184597252477495f828fd719f4c61`. |
| ACPI29 | e20273b3c | 9 | 9 | [Coordinate pairs](../../CombUnipotent/LeviExtension/PairedCoordinates.lean) over arbitrary effective coefficient algebras. Recover products in order, all powers and the comparison before an injective linear map (#798). Fresh 4908619 / `0afe00b4d37b4148926d6129b38b5203`. |
| ACPI30 | 0a75eb096 | 10 | 10 | Construct the [algebra of compatible pairs](../../CombUnipotent/LeviExtension/RelationPairRing.lean). Prove multiplication and inversion for the relations on all vectors, without quotient stability as input (#798). Fresh 4908619 / `47592e49348f4d548ec2866c089b3181`. |
| ACPI31 | fb42d2224 | 9 | 9 | Impose [total matrix and parameter relations](../../CombUnipotent/LeviExtension/TotalFibreRelations.lean). Recover the grading by [one odd power](../../CombUnipotent/LeviExtension/PairedSymbolPower.lean) on both sides and subtract it to recover the remaining coordinates (#798). Fresh 4908756 / `15a7ee66f7164383852d302465633048`. |
| ACPI32 | 15a478926 | 6 | 6 | An intertwining surjection maps the sum of entry images onto the corresponding sum. Prove the [quotient equivalence on representatives](../../CombUnipotent/LeviExtension/FibreInducedIsomorphism.lean) under kernel inclusion and exact image. Proving these conditions on sections remains part of #799. Fresh 4908756 / `2bde142c49124eb395bfd13ce8058bce`. |
| ACPI33 | a6c23ed4b | 7 | 7 | For the [actual Witt symbol](../../CombUnipotent/LeviExtension/WittGradingRelations.lean), a map killing the source annihilator, nilpotent support on the middle slice and a point with cubic grading and nilpotent orthogonal residual block, [every grading difference](../../CombUnipotent/LeviExtension/WittRelationRange.lean) lies in the original relation span on every compatible scalar module (#798). The point identities hold in the split frame. Apply to the extended sections in #799. Fresh 4908836 / `2752436eddb84d26af2b7046d98300a4`. |
| ACPI34 | a6f7a10be | 7 | 7 | [Image and quotient of spans of entry differences](../../CombUnipotent/LeviExtension/FibreRelationsQuotient.lean). Remove an identically zero parameter equation after evaluation and reindex the remaining values along a surjection (#799). Fresh 4909066 / `6cb0f9e509b64d3ca3bd774a9d5785f0`. |
| ACPI35 | fb5678a1d | 5 | 5 | [Unit](../../CombUnipotent/LeviExtension/WittUnitRelations.lean) and [Laurent](../../CombUnipotent/LeviExtension/WittLaurentRelations.lean) grading relations at every split point over the given field, with the same nilpotent and slice conditions as ACPI33, including nonreduced coefficients (#798). Evaluate any linear form on the split matrix and prove all middle forms occur by restriction. Fresh 4909066 / `76e7ba8953ea440c9e9d8705a6edda88`. |
| ACPI36 | f548b6b40 | 8 | 8 | [Extend the coefficient action](../../CombUnipotent/LeviExtension/ActionExtension.lean) to the geometric field by base change of multiplication. Check both scalar compatibilities and evaluate differences on pure tensors (#799). Fresh 4909066 / `2ad65af130cd448486e28572e4fd9eb9`. |
| ACPI37 | 114ade475 | 9 | 9 | [Target stability](../../CombUnipotent/LeviExtension/StableFunctionEntry.lean) from stability under matrix entries and both parameters. Keep the same points and scalar action on the original function space. In the unit family the two parameter checks are automatic (#799). Fresh 4909465 / `184a96dffc974beab71214e69e055798`. |
| ACPI38 | 074e4cf98 | 6 | 6 | [The split grading operator](../../CombUnipotent/LeviExtension/OrbitGradingOperator.lean) for a bilinear entry acts pointwise by the orbit entry difference. This computes the operator before scalar extension (#799). Fresh 4909465 / `fb357350e33243058eeb8eb4e3842d91`. |
| ACPI39 | 50e202663 | 10 | 10 | [Finite Laurent sums](../../CombUnipotent/LeviExtension/LaurentTotalReduction.lean) with arbitrary vector coefficients. Evaluation is onto and carries the shift and the coefficient action to the specialized operator (#799). Fresh 4909745 / `55196107afcd4129a198c49d11ddf78a`. |
| ACPI40 | 048721075 | 6 | 6 | [Regularity of actual Witt entries](../../CombUnipotent/LeviExtension/StableUnitRegular.lean) on the compact cover and the [residual quotient](../../CombUnipotent/LeviExtension/StableResidualQuotient.lean) for onto maps intertwining the entries and killing the parameter difference. This quotient still requires the kernel inclusion (#799). Fresh 4909745 / `580a86d098e04baf95300811015a16a5`. |
| ACPI41 | cf02221dd | 6 | 6 | [Covariant evaluation kernel](../../CombUnipotent/LeviExtension/StableGradingKernel.lean) over the geometric field for the given cover, subgroup and regular representation. Transport grading differences on stable sections and subtract scalar terms on pure tensors and their sums (#799). Fresh 4909988 / `4e11a77979464e3ea9e11834ef475cc8`. |
| ACPI42 | 1d721300d | 6 | 6 | [Entire parameter kernel](../../CombUnipotent/LeviExtension/LaurentParameterKernel.lean) for finite Laurent sums over a field at every nonzero parameter. The coefficients can have arbitrary dimension. Identifying the actual section space with this sum remains separate (#799). Fresh 4909988 / `33eb45ecd2d04698a28c2c0d07fa7a58`. |
| ACPI43 | b5b7b05c9 | 9 | 9 | [Restriction to the middle space](../../CombUnipotent/LeviExtension/WittMiddleRestriction.lean) and covariance of the unit entry under the specified generator action (#799). Fresh 4910120 / `36ac06fbd0a447bcbb1a0cb604c0c50c`. |
| ACPI46 | 36f5c3421 | 4 | 4 | [Evaluation onto the middle module](../../CombUnipotent/LeviExtension/StableEvaluationOnto.lean) under the classical cover, subgroup and regular action conditions. Compute the unit entry at the base point (#799). Fresh 4910120 / `690d7ad270e941f286d01c643995f6a5`. |
| ACPI47 | a8e9b3f9f | 3 | 3 | [Fibre relations on extended sections](../../CombUnipotent/LeviExtension/SectionFibreRelations.lean). The kernel criterion here is conditional on its range description (#799). Fresh 4910120 / `d9dd66d1736147889e352a824feaed80`. |
| ACPI49 | d9b944cff | 2 | 2 | [The parameter relation vanishes](../../CombUnipotent/LeviExtension/SectionUnitParameter.lean) at the fixed parameter one on stable sections (#799). Fresh 4910120 / `5976c9ad6e6441cab278708b7b1ee57a`. |
| ACPI4453 | c34d218dd | 26 | 26 | [Unit stability](../../CombUnipotent/LeviExtension/UnitCoefficientStable.lean) from generator covariance and the [unit kernel inclusion](../../CombUnipotent/LeviExtension/UnitGradingRelations.lean). Includes grading differences on stable Laurent modules, uniform finite support, extraction, insertion and extension of Laurent coordinates. The failed temporary-space attempt in job 4910120 supplied no evidence for its six unfinished requests. These targets share one replay workspace (#799). Fresh 4910347 / `c90f6e4e467a471897d4b6c03f7fc014`. |
| ACPI5058 | f0589e196 | 17 | 17 | [Unit residuals](../../CombUnipotent/LeviExtension/SectionUnitResidual.lean), two degrees of the actual Laurent entry, transport of the Laurent parameter kernel, assembly and extraction on regular covariants. This batch uses a common replay workspace (#799). Fresh 4910488 / `aa265236d64444df85124d7f2637ffd7`. |
| ACPI5970 | d54a107ca | 3 | 3 | [Unit symbol fibre](../../CombUnipotent/LeviExtension/SplitUnitSymbolQuotient.lean) on the given cover with a regular action and generator covariance. Includes the middle relation space and [quotient comparison](../../CombUnipotent/LeviExtension/SectionValueQuotient.lean). The Laurent quotient and the application to actual induction are separate (#799). Fresh 4910550 / `0b9dfb68daa34a89b268aad357a83b52`. |
| ACPI6269 | 8833853f0 | 10 | 10 | [Covariant Laurent coordinates](../../CombUnipotent/LeviExtension/LaurentSectionIdentifySingle.lean) under the coefficient intertwining identity. Transport operators after scalar extension and compute the actual entry on inverse single terms. This does not yet identify the Laurent fibre of the section module (#799). Fresh 4910550 / `26990fce5cb5474d9c63d0f760105edf`. |
| ACPI71 | ec67cf538 | 9 | 9 | [Degreewise regular covariants](../../CombUnipotent/LeviExtension/LaurentCovariantCoefficients.lean), extended kernel and evaluation on single-term operator formulas. Includes the kernel criterion for the composite evaluation (#799). Fresh 4910668 / `8db1e4aae851496e9f4de5371713b067`. |
| ACPI7275 | d9c6e78af | 19 | 19 | [Section actions](../../CombUnipotent/LeviExtension/SectionCoefficientAction.lean), the geometric single formulas and stability under the two parameter shifts and [coordinate entries](../../CombUnipotent/LeviExtension/LaurentCovariantEntry.lean), for a pointwise coefficient isomorphism and a stable unit module. The entry statement uses a classical cover and the adapted slice. Includes the grading and middle actions (#799). Fresh 4910795 / `9a438735af8c46628e90c36ae4432e4d`. |
| ACPI7678 | da95a0743 | 12 | 12 | Stability for the [full Laurent action](../../CombUnipotent/LeviExtension/LaurentCovariantStable.lean) from the unit action, the parameter kernel and the entry and scalar formulas on sections (#799). Fresh 4911002 / `9906671d13df45a08f30fee431f846eb`. |
| ACPI7980 | e84db1e63 | 13 | 13 | [Evaluation on singles](../../CombUnipotent/LeviExtension/LaurentEvaluationComposition.lean), both evaluated terms of the symbol, the vanishing parameter difference and [regular evaluation](../../CombUnipotent/LeviExtension/RegularOmegaPoint.lean) with values in extension spaces (#799, #793). Fresh 4911073 / `f3b0e37b38c14564bdeea66929782cd3`. |
| ACPI8182 | 4057b9e20 | 15 | 15 | The [quotient criterion](../../CombUnipotent/LeviExtension/LaurentActualIso.lean) under kernel containment, surjectivity, evaluation of regular operator families and [transport of pointwise identities](../../CombUnipotent/LeviExtension/RegularOmegaIntertwine.lean) (#799, #793). Fresh 4911126 / `6dee314697684e06a657f1a700b70b56`. |
| ACPI8384 | ee84788a9 | 6 | 6 | Scalar and entry transport, [kernel containment](../../CombUnipotent/LeviExtension/LaurentActualKernel.lean) and the [full Laurent quotient](../../CombUnipotent/LeviExtension/SplitSymbolQuotient.lean) at a split point with nonzero parameter and nilpotent middle value (#799). Fresh 4911351 / `48ad2eedfa3c4e86945479551c9d0541`. |
| ACPI8587 | d9de24906 | 15 | 15 | Evaluate the entry generators, identify [geometric conjugation](../../CombUnipotent/LeviExtension/GeometricConjugationFamily.lean) and its inverse at every cover character. Fresh 4911513 / `4bdd40cdb40d4a209b6720a18c4200cd`. |
| ACPI8890 | 43c3187e3 | 16 | 16 | Transport all Witt entries, the parameter and the generated submodules. The [quotient map](../../CombUnipotent/LeviExtension/SectionTranslateQuotient.lean) is an isomorphism on representatives. Fresh 4911657 / `7e94255894f84543b2ec5e540300ee0a`. |
| ACPI9192 | e173e1424 | 7 | 7 | Evaluate translated Laurent singles in every integer degree and identify the [full translated quotient](../../CombUnipotent/LeviExtension/PuncturedTranslatedQuotient.lean) at nonzero parameter. Fresh 4911844 / `0ab2aa841bbf446c956e27d1e5c63acf`. |
| ACPI9394 | 4e221f6c7 | 20 | 20 | Identify the quotient by all generator relations with the [relative tensor](../../CombUnipotent/LeviExtension/EntryTensorEquivalence.lean), including the total parameter and middle fibre. Fresh 4911954 / `0a054ebaec2543dc8654810e4500b980`. |
| ACPI9597 | 0163c411f | 21 | 21 | Use a module retraction to [extend a grading character](../../CombUnipotent/LeviExtension/OrbitPointExtension.lean) to the cover. Recover characters from compatible pairs on a proper quotient. Fresh 4912138 / `24afeaa652354e268dcf6f7dc673909c`. |
| ACPI98101 | b1cd7188b | 16 | 16 | Construct the [geometric grading](../../CombUnipotent/LeviExtension/GeometricGradingLift.lean). Extract its residual relations and a nilpotence bound from the Laurent symbol. Fresh 4912278 / `57d4ad533bd44c119dcc8b0dfdbcf617`. |
| ACPI99103 | 3be2dc7f9 | 11 | 11 | Specialize products of lifted matrices and prove the [punctured relative tensor isomorphism](../../CombUnipotent/LeviExtension/PuncturedFibre.lean), including the images of all Laurent singles. Fresh 4912278 / `96b465c0eb7449738d7914a7316db2bc`. |
| ACPI104105 | f338f4fa4 | 15 | 15 | Compress the two-sided grading kernel to the middle block over a field extension and recover [the translated form](../../CombUnipotent/LeviExtension/GeometricConjugationShape.lean) with nilpotent middle value. Fresh 4912278 / `edb67884d2f5498d81954d53bfec7722`. |
| ACPI106107 | 6f48cfa70 | 5 | 5 | Use the proper section relation space to lift an arbitrary punctured point and characterize the [nonzero tensor fibres](../../CombUnipotent/LeviExtension/PuncturedFibreSupport.lean) in both directions. Fresh 4912463 / `41a864115a3a46ef8ed289801198ebf8`. |
| ACPI108111 | 6b12d1ef3 | 29 | 29 | Construct regular Levi operators on the middle space, prove preservation of nilpotence and identify the [middle tensor at a complex point](../../CombUnipotent/LeviExtension/MiddleComplexFibre.lean) after extension of scalars. Fresh 4912753 / `50d67d5de059406ba2eedd05240b7f1c`. |
| ACPI112113 | aa9a7b8b9 | 13 | 13 | Use regularity and coordinate covariance to compare [translated middle fibres](../../CombUnipotent/LeviExtension/LeviMiddleRank.lean) with the original complex point quotient. Fresh 4912753 / `d49bb5b17a8a439d98f1e01596d149a0`. |
| ACPI114 | 0b913e10f | 1 | 1 | Compute the [punctured tensor dimension](../../CombUnipotent/LeviExtension/PuncturedFibreRank.lean) at the total matrix associated to a translated nilpotent representative and a nonzero parameter. Fresh 4912753 / `c3e4463f29b7493798e9fe3cc419b8d6`. |
| ACPI115116 | 9fbeb631d | 14 | 14 | Compare [transverse field ranks](../../CombUnipotent/LeviExtension/TransverseFibreRank.lean) under a surjective presentation, localization and extension of fields. Check polynomial characters on constants and generators. Fresh 4913008 / `96daafaf57eb4d6784b1329cd405f2fd`. |
| ACPI117119 | 9649fa4c1 | 21 | 21 | Prove [localization of the scalar image](../../CombUnipotent/LeviExtension/TotalCoordinateLocalization.lean) and [evaluate the polynomial tensor rank](../../CombUnipotent/LeviExtension/TotalPunctureRank.lean) for a character on this algebra. Fresh 4913181 / `f4cb172f024d46e1b8aa4de7fc2fdc40`. |
| ACPI120 | dab6fd588 | 1 | 1 | Read a [single effective Laurent graph summand](../../CombUnipotent/LeviExtension/LaurentGraphRank.lean) as the dimension of a complex middle point quotient. The character must act on the layer scalar algebra. Fresh 4913181 / `2cb123dea0cf4a64adc3a5a1924e23c3`. |
| ACPI121 | 78feafe52 | 7 | 7 | Recover [scalars on each component](../../CombUnipotent/LeviExtension/GraphScalarRestriction.lean) of a given transverse splitting. Fresh 4913181 / `d01605e408e14435a174a2e7e3d512d2`. |
| ACPI122 | 65822dc77 | 8 | 8 | Read [Cartan graph coordinates](../../CombUnipotent/LeviExtension/FormalGraphCoordinate.lean) from the common section after transverse restriction, including the nonzero parameter. Fresh 4913181 / `9a1530a63fde436bb8a0113cc3ad9af9`. |
| ACPI123125 | d005d7f99 | 27 | 27 | Prove the [ambient chart tensor comparison](../../CombUnipotent/LeviExtension/PolynomialChartRank.lean), zero rank off support and [surjectivity](../../CombUnipotent/LeviExtension/MatrixChartSurjective.lean) of the finite chart presentation. Fresh 4913587 / `581e59276dca46e2a0ae9edfe6a4983d`. |
| ACPI126127 | 8c0ce16d7 | 15 | 15 | [Descend a linear coefficient assignment](../../CombUnipotent/LeviExtension/MatrixChartFactor.lean) to the chart and detect the annihilator condition in the effective algebra pointwise. Fresh 4913716 / `3c1f3b45740445b08cd9152e584e25b8`. |
| ACPI128131 | 9c85af58e | 23 | 23 | [Kill the Cartan relations](../../CombUnipotent/LeviExtension/LaurentCartanEntry.lean) in the actual Laurent ring for a middle slice module. [Construct the unique chart action](../../CombUnipotent/LeviExtension/LaurentCartanFactor.lean) and [compare ambient field ranks](../../CombUnipotent/LeviExtension/AmbientChartComparison.lean) with polynomial evaluation. Fresh 4913787 / `b4549f53d343485e937726aff7caa548`. |
| ACPI132135 | 9de4c87d4 | 18 | 18 | [Localize the ambient action](../../CombUnipotent/LeviExtension/LaurentCartanAlgebra.lean), [stabilize the Laurent covariants](../../CombUnipotent/LeviExtension/AmbientLaurentAction.lean) and [read one graph](../../CombUnipotent/LeviExtension/AmbientLaurentGraph.lean) from its translated matrix. Reconstruct the matrix from a chart character. Fresh 4913967 / `5a6da121f2b048bc8b8a9795f0c2214d`. |
| ACPI136140 | 36ad9fe9e | 20 | 20 | [Reconstruct the transverse matrix](../../CombUnipotent/LeviExtension/ChartSeriesPoint.lean) from the common section. [Compute each rank](../../CombUnipotent/LeviExtension/CartanLayerRank.lean) and [sum the middle fibre dimensions](../../CombUnipotent/LeviExtension/CartanLayerLength.lean) from the localization, central lattice, orbit bases and geometric identifications. Fresh 4914125 / `28902b3989a54eb99d00d3f7a5396165`. |
| ACPI141146 | d3d219724 | 30 | 30 | [Detect a branch](../../CombUnipotent/LeviExtension/PathGraphExistence.lean) by its character and [reindex the fixed product](../../CombUnipotent/LeviExtension/PathSeriesEquiv.lean) by distinct paths of the right size. [Read central layer ranks](../../CombUnipotent/LeviExtension/PathSeriesLength.lean) from the absolute entries of the specified paths under the central lattice conditions. Fresh 4914468 / `fb091cd72e90490fbc5b315e3ce16c2f`. |
| ACPI147150 | dfd680b7f | 28 | 28 | [Translate the finite chart](../../CombUnipotent/LeviExtension/CenteredChartShift.lean) and [recover its quotient action](../../CombUnipotent/LeviExtension/CenteredChartQuotient.lean). [Extend paths uniquely](../../CombUnipotent/LeviExtension/CompletedPathClass.lean) from a presented algebra to its completion. Fresh 4914793 / `c5f90016abbd48c18bf3269eabc20798`. |
| ACPI151160 | be481aa4e | 37 | 37 | [Construct the positive Cartan section at the given signed matrix](../../CombUnipotent/LeviExtension/CartanSeriesBranches.lean), [translate and lift the paths](../../CombUnipotent/LeviExtension/CartanPathLift.lean) and [apply the length formula on the actual completed image](../../CombUnipotent/LeviExtension/CartanPathLength.lean). [Compare the source layer sum with the integral cycle coefficient on a permitted term](../../CombUnipotent/LeviExtension/SignedLayerTransport.lean). Fresh 4914990 / `fd29d8f5f6264de392331d9b7ae184ac`. |
| ACPI161169 | 92086ca07 | 38 | 38 | [Verify the centred incidence of the actual Witt pencil](../../CombUnipotent/LeviExtension/IncidencePathValue.lean). [Transfer polynomial identities](../../CombUnipotent/LeviExtension/AmbientPathEval.lean) first in the time variable and then to the two regular characters. [Read its ambient entries in the finite chart](../../CombUnipotent/LeviExtension/PencilEntryValue.lean). Fresh 4915269 / `3166dabb007c442ca5ed78e575e3d6ec`. |
| ACPI170174 | ddffc7c06 | 10 | 10 | [Evaluate every incidence-slice relation on the geometric Witt matrices](../../CombUnipotent/LeviExtension/PencilPathEquation.lean), [descend both equation families](../../CombUnipotent/LeviExtension/PencilPathEquations.lean), and [derive the central length](../../CombUnipotent/LeviExtension/PencilPathLength.lean) under the remaining path and lattice hypotheses. Fresh 4915563 / `29a4ebd4f03b487a8af220d7402e1a94`. |
| ACPI175184 | 64d7566f2 | 42 | 42 | [Solve the transverse equations from a triangular differential](../../CombUnipotent/LeviExtension/SeriesPathCorrection.lean), [construct the centred character](../../CombUnipotent/LeviExtension/FormalPointConditions.lean) and [deduce length from distinct corrected Lie algebra tensors](../../CombUnipotent/LeviExtension/CorrectedPathLength.lean). Fresh 4915845 / `7cef60f4493b40b4816bfc74c0a89169`. |
| ACPI185193 | ab5d3f8d6 | 49 | 49 | [Expand the centred regular family](../../CombUnipotent/LeviExtension/CayleyPathExistence.lean), [differentiate a moving Cayley conjugate](../../CombUnipotent/LeviExtension/CayleyPathBase.lean), [control its signed germ](../../CombUnipotent/LeviExtension/OrbitChartEntry.lean) and [construct a compact lift of the signed orbit tangent](../../CombUnipotent/LeviExtension/OrbitChartParameter.lean). Fresh 4916198 / `0231b276f1164acf8a4f7044045f907d`. |
| ACPI194202 | 2be12e831 | 31 | 31 | [Identify the exact positive section coordinates](../../CombUnipotent/LeviExtension/OrbitChartSection.lean), [construct a transverse correction in the Lie algebra](../../CombUnipotent/LeviExtension/CayleyPathSection.lean) and [apply it to a signed pencil with regular quadratic remainder](../../CombUnipotent/LeviExtension/SignedPencilPath.lean). [Restore the absolute operator readings](../../CombUnipotent/LeviExtension/SignedPencilAbsolute.lean). The ordinary and exceptional signed pencils and their geometric identifications remain to be supplied. Fresh 4916559 / `da5e52188dcd4dd6854ca396f8fac1fd`. |
| ACPI203210 | 4423dc0c2 | 41 | 41 | [Lift geometric characters from specializations on a principal open](../../CombUnipotent/LeviExtension/GeometricFibreLift.lean) and [put a finite list of rational readings on the same open](../../CombUnipotent/LeviExtension/FamilyReadingLocal.lean). The open must meet the support of the specified point. Fresh 4916869 / `512f8f8dcdbd4b3785c5f522a017d9a6`. |
| ACPI211218 | f5eb49d02 | 25 | 25 | [Lift a tuple of rational readings](../../CombUnipotent/LeviExtension/RationalGraphLift.lean) and [specialize a tensor while prescribing time](../../CombUnipotent/LeviExtension/PencilSectionLift.lean). [Evaluate a regular operator at an actual complex point](../../CombUnipotent/LeviExtension/GeometricMotionAgreement.lean). Applying the lift requires a complex realization throughout a punctured neighborhood. Fresh 4917946 / `a55d3d303512482da65442e62ced5ac4`. |
| ACPI301306 | 728225b9c | 20 | 20 | [Separate finitely many simple modules on finitely many vectors](../../CombUnipotent/LeviExtension/WindowDensityIsolate.lean) and [recover every integer multiplicity](../../CombUnipotent/LeviExtension/WindowTraceMultiplicity.lean) from projected traces on a spanning set. The simple modules are pairwise nonisomorphic and every projected space is nonzero and finite dimensional. This is the algebraic separation step of [#781](https://github.com/jiajunma/unipotentrepn/issues/781). Fresh 4918367 / `07fb76ef579d4261814791ac46059216`. |
| ACPI219229 | f27294734 | 28 | 28 | [Lift two compact actions](../../CombUnipotent/LeviExtension/CompactPencilLift.lean) and [construct a corrected formal pencil with both geometric characters](../../CombUnipotent/LeviExtension/CompactPencilPath.lean). Requires a signed pencil already realized on the punctured neighborhood. Separation and the actual signed block construction are separate. Fresh 4918618 / `cdf6149f45e0427aafd2fb34588564b2`. |
| ACPI307317 | becc80304 | 32 | 32 | [Preserve exactness under compatible split projections](../../CombUnipotent/LeviExtension/WindowExactExact.lean), [compute the trace along a filtration](../../CombUnipotent/LeviExtension/WindowFamilyTrace.lean) and [test simple multiplicities on ordered products](../../CombUnipotent/LeviExtension/WindowWordMultiplicity.lean). Requires covariance, generation and the specified finite projections. See the [scope of I1](ac/projected-traces.md). Fresh 4918618 / `bd8f3d1559294bcab7db86b9d5354d2d`. |
| ACPI318319 | edda78057 | 2 | 2 | [Test the multiplicities in two finite series](../../CombUnipotent/LeviExtension/WindowFamilyMultiplicity.lean) from equality of ordered projected traces. Requires compatible split projections, generation, covariance and the listed simple factors. Fresh 4918880 / `ccdd058dc4ba4ed6935ddda254cdef34`. |
| ACPI230243 | 5bb201706 | 25 | 25 | [Separate the corrected displacements](../../CombUnipotent/LeviExtension/CompactPencilFamily.lean) by their tangent vectors and [sum all transverse layer ranks](../../CombUnipotent/LeviExtension/CartanPositiveLength.lean) for regular pencils with the signed count. Requires punctured realizations, distinct velocities modulo commutators, the time and layer hypotheses, and the specified coefficient action. Fresh 4919146 / `c5172d997d5b494fb500ca071338f7df`. |
| ACPI320331 | 382bf03de | 34 | 34 | [Construct a common compact functional](../../CombUnipotent/LeviExtension/WindowCompactKernel.lean) and [derive a natural idempotent](../../CombUnipotent/LeviExtension/WindowNaturalIdentity.lean) for locally finite actions with continuous coefficients. The actual comparison of induced traces remains open. Fresh 4919146 / `a0fd2c09818d49f9bb8bc2e67f20fc6d`. |
| ACPI244250 | 70ea2b0dd | 33 | 33 | [Test commutators on the kernel](../../CombUnipotent/LeviExtension/PencilCommutatorSeparation.lean), construct the [plane](../../CombUnipotent/LeviExtension/PencilPlaneSign.lean) and [four-dimensional](../../CombUnipotent/LeviExtension/PencilFourDeformation.lean) operators, and [normalize two kernel directions](../../CombUnipotent/LeviExtension/PencilShortNormalized.lean). These are local statements on the specified vectors. Fresh 4919423 / `1190b26acf3f4955bc3403625c08a092`. |
| ACPI251255 | 15894a760 | 19 | 19 | [Determine the exceptional position](../../CombUnipotent/LeviExtension/PencilDoubleSeparation.lean) and [count long strings](../../CombUnipotent/LeviExtension/PencilDoubleFormula.lean) under good doubling. [Produce the plane](../../CombUnipotent/LeviExtension/PencilShortModel.lean) from the marked short pair and [separate its two velocities](../../CombUnipotent/LeviExtension/PencilShortTangent.lean). No punctured conjugation or lattice comparison is assumed or concluded here. Fresh 4919802 / `82ac612971764ad69ca924f4e1830662`. |
| ACPI256268 | bc4d7ecca | 52 | 52 | [Construct the signed velocity family](../../CombUnipotent/LeviExtension/PencilDoubleDeformation.lean) for good doubling with the given first height. [Prove a quadratic pencil relation](../../CombUnipotent/LeviExtension/PencilChainClosed.lean) on each long string and generate its top powers. Still needs the global realization and module comparisons. Fresh 4920006 / `ecc93d6b3c7a439ea6fe865a1218eee8`. |
| ACPI269277 | 6604023db | 25 | 25 | [Split each long string](../../CombUnipotent/LeviExtension/PencilStringRealization.lean) of the actual graded model by a linear equivalence at every nonzero parameter. Includes the empty shortened string. This is a single-row calculation, before matching forms, compact orbits and the induced lattice. Fresh 4920149 / `c43bd59fae0d4ef6a9ba86136c36a3f6`. |
| ACPI278285 | 68dadfd35 | 31 | 31 | [Correct a graded intertwiner](../../CombUnipotent/LeviExtension/PencilOrbitConjugate.lean) to a complex compact isometry and [match the semisimple part](../../CombUnipotent/LeviExtension/PencilOrbitMatrix.lean) to a fixed parabolic grading. Uses a simultaneous graded model and the outer dimension. Fresh 4920566 / `cea37de8ab0a4d61a140e98919dc25a0`. |
| ACPI286293 | b601ce0e3 | 25 | 25 | [Realize the punctured family in one parabolic](../../CombUnipotent/LeviExtension/PencilOrbitFormula.lean) with a fixed nilpotent middle element and a graded isomorphism to the residual model. Requires simultaneous frames, skewness, oddness and the height equality. The assembly, source marks and normalized section lattice are separate. Fresh 4920974 / `c767c967fdfd424ca776d4020e6f2f54`. |
| ACPI294400 | 93ffe25fe | 19 | 19 | [Assemble the graded frames](../../CombUnipotent/LeviExtension/PencilWittFormula.lean) over all rows. The isomorphisms on each row and the total root dimension are hypotheses. Fresh 4921115 / `ed9d4819215f468a8e8109948093ae34`. |
| ACPI401410 | 2215b82c1 | 31 | 31 | [Identify the two root coordinates](../../CombUnipotent/LeviExtension/PencilColumnRealization.lean) on long rows, [retain a short row](../../CombUnipotent/LeviExtension/PencilColumnClosed.lean), and [construct the split plane](../../CombUnipotent/LeviExtension/PencilColumnSplit.lean) when its primitive space is symmetric with the required grading. Fresh 4921354 / `7417d4a7320041e48fb62912b4a03b3f`. |
| ACPI411415 | 2f456ca35 | 17 | 17 | [One row at both orientations](../../CombUnipotent/LeviExtension/PencilColumnFormula.lean). Choose the linear and quadratic coefficients before the parameter. The split case at length one requires the symmetric primitive plane of grading signature (1,1). Fresh 4921354 / `07e883a8be1c4db19d3248195208bfec`. |
| ACPI416427 | d2194e1f9 | 43 | 43 | [Choose the corrections](../../CombUnipotent/LeviExtension/PencilResidualDeformation.lean) on all rows, [realize the residual strings](../../CombUnipotent/LeviExtension/PencilResidualRealization.lean) when the root width equals the flag dimension, and [detect the velocities](../../CombUnipotent/LeviExtension/PencilResidualTangent.lean) modulo commutators. Fresh 4921710 / `832ed4982d414103b643b97169e431f3`. |
| ACPI428440 | 413077b0d | 34 | 34 | [Two signed sections at the given target](../../CombUnipotent/LeviExtension/PencilFibreTangent.lean) with the width and split-plane conditions. The inducing diagram and the filtered-module comparison are separate. Fresh 4922029 / `d7729fd6970347e3ae36fbcf14615242`. |
| ACPI441451 | 037c98f0a | 30 | 30 | [Recover the signed middle](../../CombUnipotent/LeviExtension/PencilLimitOrbit.lean) at both orientations of a permitted doubled term. This uses the exact flag dimension, the source height and a fitted target. Fresh 4922373 / `53e67d6277d345af8fc6c0a8f0ca6f04`. |
| ACPI452458 | ac1b90222 | 17 | 17 | [Use the same middle representative](../../CombUnipotent/LeviExtension/PencilLimitLift.lean) and [compute transverse length](../../CombUnipotent/LeviExtension/PencilBranchFormula.lean) at a permitted term. The localized lattice, regularity and layer conditions are explicit. Fresh 4922830 / `a6d27473406843678b79fb6a5dd4b84e`. |
| ACPI459471 | e330dda43 | 37 | 37 | [Invert the signed rule](../../CombUnipotent/LeviExtension/PencilInducedFormula.lean) for a split target and a reference shape, allowing trailing zero pairs. Fresh 4923226 / `ed29090c582544fdb4a1dfd17c8bf5ef`. |
| ACPI472479 | 97995874a | 21 | 21 | [Resolve the signed alternatives](../../CombUnipotent/LeviExtension/PencilSliceOrbit.lean), including the empty label set, and define the fibre cycle of one source layer. Fresh 4923226 / `23779ee02b8f4032a92a0a46b1d21a65`. |
| ACPI480484 | 6b10209f3 | 13 | 13 | [Identify transverse length with the induced coefficient](../../CombUnipotent/LeviExtension/PencilRankFormula.lean) at every fitted doubled target. The localization, parameter regularity and free layers are hypotheses. Fresh 4923226 / `a4100a9574e946d9b11c6da9375e7311`. |
| ACPI485488 | b02f5f198 | 12 | 12 | [Sum over source layers](../../CombUnipotent/LeviExtension/PencilSpecialRank.lean) and [exclude points outside the target list](../../CombUnipotent/LeviExtension/PencilSpecialClosed.lean) for the indicated signed cycle. Fresh 4923226 / `328754e9a2464039819f60b4f5337ac7`. |
| ACPI489497 | 27c5c3748 | 30 | 30 | [Translate the defining equations](../../CombUnipotent/LeviExtension/PuncturedEquationShift.lean) into the kernel of the effective chart action for middle modules killed by the orbit ideal. The proof uses simultaneous polynomial lifts. Fresh 4923967 / `3125cb3ca4b04977b537d44aee408a8b`. |
| ACPI498505 | 719f4b55f | 24 | 24 | [Transfer regularity](../../CombUnipotent/LeviExtension/ParameterCompleteTransfer.lean) along a surjection and flat extension, then [through an annihilating quotient](../../CombUnipotent/LeviExtension/ParameterCompleteProjection.lean). [Clear denominators](../../CombUnipotent/LeviExtension/LatticeParameterInduction.lean) and [recognize localization](../../CombUnipotent/LeviExtension/LatticeParameterModule.lean) on a submodule. Fresh 4923967 / `4f7c30a6ded64a64bac632df2401bc09`. |
| HWT1 | cb63e1ff79 | 7 | 44 | Action identifications, tensor diagrams, joint maps, series and the source implication. Fresh, job 4892526, request `d6af92eca743458e90d103bf2f649e06`. |
| HWT2 | cb63e1ff79 | 10 | 34 | Registration on the underlying categories and pairs, descent, the quotient comparisons and conditional packet conclusions. Fresh, job 4892526, request `c0486b19bf144d3bbdaf9a7845d01a25`. |
| HWT3 | cb63e1ff79 | 22 | 60 | Affected chart, series, smooth model, integral, Siegel and mixed parameter applications. Fresh, job 4893063, request `ee980eb1fcae4bfd9cb679e66e20e489`. |
| HWD1 | 2165a9c9ac | 1 | 3 | Smooth source separation, independence of the parameter and exhaustion at the stated upper bound. Fresh, job 4892597, request `9b04e5a2843a475c8298a49f7659a74e`. |
| HWD2 | 856a7d6cd3 | 1 | 5 | Isomorphism across choices, the two classification deductions and the combined six-row result. Fresh, job 4892769, request `0e2ae8571abd40e3a56eedd18354aef4`. |
| HWD3 | c5dc374c74 | 2 | 8 | The same eight results after the underlying tower and category imports changed in #334. Fresh, job 4893184, request `1e5eee6474914d69a88990896aa3989a`. |
| HWJ1 | 8a539981c1 | 11 | 25 | Normalized oscillator actions, smooth pairs, open quotients, compact layers, the admissible source and input twist. Fresh, job 4892823, request `1167bb366d31445ab2325f280abb0efd`. |
| HWJ2 | 2593788e5e | 8 | 12 | The revised class, the selected entry, prefix assignment, integral plan, conjugate step and quotient statements. Fresh, job 4892962, request `bd56224d314d4381bd3f9e86d9a4cd75`. |
| HWJ3 | ed193cec35 | 10 | 19 | Revised native pair scope, the affected compact source theorems, history, descent, classification and Siegel results. Fresh, job 4893525, request `bc3e700508754759acfb77e800a9c9f9`. |
| HWJ4 | bc57c243ec | 3 | 7 | Dense Rallis embeddings, compact finite vectors and the two integral presentations after qualifying the compact source. Fresh, job 4893630, request `d3cc7b61eee04d75a47704ed0f8b46d9`. |
| HWA1 | ab0ac899a8 | 2 | 6 | Matrix filtration and graph in the scalar case, including the appearing specializations. Fresh, job 4893443, request `311c70d6eb8f4dfda3c67b82a0b34fed`. |
| HWA2 | c15b750e16 | 14 | 36 | Ambient closure and graph, compact multiplicity, character comparisons, finite families, raw and sharp bounds. Fresh, job 4893546, request `d19aa729ee504100b03b554355611c0f`. |
| HWA3 | 5b8f3717a5 | 16 | 42 | The matrix, phased ambient and application targets after the selected-row changes to their imports. Fresh, job 4893656, request `681d50035cb5464b8455e47a1fb0a448`. |
| HWS1 | 9194a4d69d | 6 | 12 | Scalar problem and ordinary criterion, selected upper diagram, strict lower family including the empty endpoint and actual union. Fresh, job 4893836, request `50a78fcb3b2b4e05a0c425f3f8ff291b`. |
| HWS2 | ed33aa89ab | 56 | 256 | Revised model data and local class, phase and test lists, the character and integral arguments, mixed and good conclusions, descent and Siegel applications. Fresh, job 4893989, request `e219df78d847408db72c29f24d8cb543`. |
| HWN1 | d029aedfc1 | 4 | 16 | Pullback, coordinate transport, the comparison predicate and its identity witness. Fresh, job 4893877, request `2fb489e18200429b824e66684874d481`. |
| HWN2 | d029aedfc1 | 3 | 23 | Duality and closure from a real model, normalized catalog and smooth tower applications. Fresh, job 4893877, request `9f5742f6a77949cbbe570203bd77dab3`. |
| HWN3 | dc003d7bb6 | 4 | 26 | Cartan pullback and HWN2 after the scalar scope migration. Fresh, job 4894141, request `bcd865a227834de48eabca0a896a11a7`. |
| HWK0 | 7a21e10688 | 1 | 2 | Degree and equivalence of the normalized pair in the lower comparison file. Fresh, job 4894212, request `b218f684f9204176946a6f25fe52a79a`. |
| HWK1 | 79c067978e | 22 | 100 | Native chains, joint maps, real transport, smooth towers, separated parabolic input and affected modules. Fresh, job 4894082, request `4f509587e73e4b5597ab170f904b65bd`. |
| HWK2 | cfa55e3bf5 | 27 | 140 | Two smaller local structures, real quotient comparison, the source theorem and their callers. Fresh, job 4894465, request `212c2ebf46004172993c740d658dd3ff`. |
| HWK3 | c6070bd4f5 | 109 | 523 | Integral and mixed callers, classical bridges, smooth consequences and affected public results. Fresh, job 4894755, request `53195a0830ea4acb8eaea3cd988f267d`. |
| HWV1 | fe1edfc811 | 6 | 9 | Category, length, real chart, generated modules and distribution character spaces. Fresh, job 4894441, request `a34d03bf3bdb40339d3a1a96d333b1d8`. |
| HWV2 | 14469294ab | 6 | 10 | Strict exact transport, real category and target charts, identity chart and affected definitions. Fresh, job 4894805, request `11dbd678c20b48d6a52ecc24bbfbf237`. |
| HWV3 | 080ade7f8c | 5 | 20 | Series in the original catalog and the affected Howe, center and scalar callers. Fresh, job 4894984, request `b211dccd66894588ae5d8ce5a7178401`. |
| HWX1 | 2ac7e8e39d | 7 | 85 | Character projection from a block filtration and the two applications. Fresh, job 4894814, request `f0543bb99cff41f1ad79ccfa0666d1de`. |
| HWX2 | 242b9de3d4 | 15 | 129 | Character transport, projection, individual length in the oriented section and affected callers. Fresh, job 4894999, request `18de3909d3164010a447a2670a9e3e3a`. |
| HWVX | 4046f37462 | 8 | 25 | Integrated real series, comparisons, affected definitions and filtered projection. Fresh, job 4895239, request `38c7dc4019524d8c8ec010ab17dd5b23`. |
| HSC2 | bbf43dd70a93 | 14 | 62 | Both chain conditions on scalar sections, including positive even common grade in the C and metaplectic rows. Fresh job 4907939, request 701862fc4fac4904b18d0c32191d7868. |
| HSC1 | 252574d9efd2 | 15 | 50 | Scalar chains on arbitrary inducing planes except positive even common grade in the C and metaplectic rows. Fresh job 4905791, request b2a6d83830404b7e859604add9ad9455. |
| HDBL1 | 31506d39d2d0 | 13 | 67 | Finite length and closure on the full cover and determinant kernel, trace expansions, principal and quaternionic filtrations, and the two halves with their stated inputs. Fresh job 4903857, request cdc9ad8019a94744864c2925d7c60dcc. |
| HREST1 | a50d2345cf3e | 4 | 19 | Both chain conditions for a sign kernel, the actual orthogonal subgroup map and closed subrepresentations. Fresh job 4902985, request c8fb240688e140ec8f76d65ac241f78a. |
| HWY1 | 9fcf708d9e | 1 | 1 | Composition series on the same actions by membership transfer. Fresh, job 4894814, request `1320152cede041bcb1269a7acac375a7`. |
| HWVI | 868036c25a | 7 | 23 | Affected chart, generated object, catalog and good applications. Fresh, job 4895649, request `118a7271d9954812a21be616e9d96028`. |



| HWL1 | 51a6aa25d1 | 7 | 50 | Closed subquotients, signature validity and native smooth tower independent of the local registry. Fresh, job 4894525, request `02d3c607dc304a0283c900f21d669fce`. |
| HWL2 | 6a868ef2f1 | 5 | 20 | Chart and length predicates, smooth finite length, scoped rows and the reduced local structures. Fresh, job 4895340, request `c257a6a4342943e8900c59637c702614`. |
| HWL3 | b4eec0e06f | 151 | 697 | Valid tower series, original phased residuals, natural scalar chains, actual flags, comparison and integral callers. Fresh, job 4895958, request `757d17435b4a4d5fa7b011f150100634`. |
| HWL4 | 54c4cb6786 | 158 | 762 | Mixed and standard characters, chart and block callers, wavefront, oscillator center and public applications after the signature changes. Fresh, job 4896333, request `53ca0a08d294454fb112e39de38826d4`. |
| DLT1 | 45771e5cdc | 3 | 5 | Transport, uniqueness and the selected maximal ideal on all three matrix families. Fresh, job 4896499, request `a6f9ce53b91b4f5ba341a105496618ab`. |
| DLM1 | abd6914d6 | 7 | 18 | Lie and enveloping coordinates for the original defining space, Duflo on each real oscillator chart, and pullback of the maximal ideal for the specified character. All ten theorem roots have empty registered field paths. Eight definitions. Fresh job 4899249, request 3711bec8420f46a49f25a6626873af96, record job 4899590. No replay cache hits or extra axioms. Build, Audit, Reader and field checks in job 4899247 covered 13027 modules, 154907 declarations and 59645 distinct linked names. The [attribution table](jams_authors.tsv) records the ten translations. |
| HWC1 | 809cc6bb01 | 13 | 31 | Complete atlas, actions, real series and label criterion. The same batch covers reciprocal scalar chains in #500. Fresh, job 4896751, request `7dd12cc4401943248b754604963fbb4d`. |
| HWC2 | e303879a58 | 1 | 1 | Closure, both directions of the graph and multiplicity for the complete quotient tower. Fresh, job 4896840, request `7d2d728ebf8b48e7a35c2672dd25b903`. |
| JAM1 | 40c060faaf | 1 | 12 | The three complex matrix families, upper triangular Verma ideal, invariant center and proper maximal stable ideal test. Fresh, job 4892046, request `50d625987b35487d81475c9104c9ff51`. |
| JAM2 | 40c060faaf | 1 | 7 | The derived action along real subgroups and the smooth moderate-growth and compact-finite length tests in type A. Fresh, job 4892046, request `8bc9abf019874f2889025149f790f03d`. |
| JAM3 | 40c060faaf | 2 | 21 | Table 2.1, special actions, the closed proposition, the split by real form and the invariant form equivalence. The three unitarity obligations are open. Fresh, job 4892046, request `f7047db14ca240748c25425c5705bb18`. |
| AV1 | 79cfaa3530 | 13 | 183 | Definitions 3.1 and 3.2, the simple basis model, PBW varieties, matrix, coefficient and orbit tests. Four projections concern #22–#25 and are inputs. Request 466bf1882c5d45ffb5c01dca422784ae, job 4882975. |
| AV2 | 4420886338 | 4 | 35 | Simple quotients, adjoint exponentials and primitivity. Four matches with the AV1 specifications. Recheck Foundations after replacing three fields by proofs. The remaining projection is #25. Request 3c2d2935074742378291f65d7c8751d9, job 4883135. |
| AV3 | 99dc8ea1f8 | 5 | 47 | Comparison, graded images, matrix entries and the tensor estimate of #25. Rechecked Foundations without an assumption for tensor symbols. All three named specifications matched. Fresh CPU job 4883300, request b7d93f332a6845fe8396cf12a146ad24. |
| AV4 | 09050635c8 | 5 | 65 | Central projection, two shifts, the regular cutoff, finite lifting and category statements. Includes nine input projections, tracked in #28–#36. Fresh CPU job 4883346, request 6c6caffa062840f0a964883028a0c523. |
| AV5 | a605586ead | 5 | 58 | Real exact character, regular injectivity, the two actions and restriction under Verma bases, dominant translates and the formal input of #38. Includes one projection. Fresh CPU job 4883416, request 7f8c7afa013143c094478654c338ec5a. |
| CP610 | 65fef42f045e | 7 | 45 | Counting 6.10. The operator criterion is equivalent to stabilizing the prescribed plane on every original bad block. Fresh job 4908370, request 7eddaa9d3efc43dfb09d42fa078c28ab. |
| WD1 | 806d8799f7 | 5 | 39 | Counting 6.7. Split test on all ten standard spaces, compatible Cartan operator and half-dimensional planes, including zero. Three fresh requests. |
| WD2 | c58aa7510b | 5 | 33 | Counting 6.8 and the products in 6.9. Top wedges in both quaternionic parities, uniqueness in all ten cases and inertia under orthogonal sums. |
| AV6 | c5e6666aa6 | 6 | 37 | Verma basis, restriction to smaller lattices, real evaluation including #38 at singular parameters, and the finite-length AV union. Fresh job 4883498, request e3c73419f1684e8282aa34c9c25d7a22. Field diagnostics 4883534 on the restriction, evaluation and family theorems (five classes). |
| AV7 | 4f1f85d7ef | 4 | 51 | Counting 3.27, sublattice restriction, the real category and direct Verma inputs #40–#48. Fresh job 4883551, request 1404d2d23d76469f84c70e1b45ad40d7. Field diagnostics 4883570 for the four classes used in 4.4. |
| WD3 | 953dd233df | 8 | 58 | Counting (6.19) and (6.23). Ten standard space products, necessity in the unitary cases, ordinary block actions and a pointwise fixed negative line in B. |
| TY1 | 1e8f68c4fc | 4 | 58 | Counting 7.1–7.3. Marked involutions, paired and single letters, both restricted signs and orbit classification through rank zero. Fresh CPU job 4883568, four requests. Includes the registered permutation action. |
| DB1 | 9851ffaad9 | 16 | 100 | JAMS 7.9 and 7.10 on a fixed doubled group, including the parity range, the scalar quotient, the determinant twists and strictness. Fresh job 4883571, request e871938d554a4f41bc0aacaa390d8a21, snapshot 77e92bbffb505dcd9223de7dbdb0dc23bfb81ee60190a79915a7dba6b8671fce. No build or replay cache hit. Field diagnostics 4883525 on ten declarations. |
| AV8 | a09a612cb3 | 5 | 44 | Equations (3.5), (3.9), integer block support, the cells and singular evaluation. Fresh job 4883590, request 6eb3bb5829ee4164bd575b187a61e8e8. Field diagnostics 4883661 separate linkage, comparison, regular translation and the wall inputs. |
| WD4 | 30c90712ed | 9 | 82 | Counting (6.19) and (6.23) for unitary determinant covers. Signed coordinates, topological coverings of the block images, exact fibres and agreement with the ordinary actions, including empty blocks. |
| TY2 | 10cd58003b | 5 | 59 | Counting 7.1–7.3 and (4.6). Orbit quotients, arbitrary representatives, real, quaternionic and both unitary orbit sums, coroot tests and stabilizers of the compact subspaces. CPU jobs 4883640 and 4883650, five fresh requests including the finiteness instance. |
| DB2 | 804ab6d224 | 4 | 25 | Simultaneous paired integrals and the exact support on the given blocks. Fresh job 4883665, request 505040e0bda54ced804de93145c3be0a, snapshot 4b690044b876583dc82f81a037cc61ec5de72f83db9949393b7276b6e1547628. No build or replay cache hit. Retry after 4883642 ran out of scratch space before inspection. Field diagnostics 4883525 on nine declarations. The proof reconstructing the record in `support_iff` visits the empty fields too. Its right side lists all requirements. `all_orders` and `all_rallis` use only #26, #27 and #37. |
| AV9 | abdbbf2c6b | 4 | 42 | Counting 5.1, support equality at all regular values, ad-nilpotent localization. Fresh job 4883677, request af1f1044151940c3a33b2d5a1dbb548b. Field diagnostics 4883716 for regular_AV, cutoff_span and count on the same source. |
| TY3 | 70ad777da2 | 7 | 47 | Counting (4.6) for type A, #67. Imaginary reflections, the semidirect product for every ordering, uniqueness over the complex units and restriction to the marked stabilizers. Fresh CPU job 4883724. Shared endpoint lemma and updated permutation support API required a new replay of the affected modules. Only final evidence is recorded. |
| WD5 | 7125756645 | 8 | 100 | Counting (6.23), #73. Positive frames, normalized square-root lift, two-cocycle and signed block sum in every signature, including empty summands. No external inputs. |
| DB3 | 20e5896f | 15 | 41 | Constructed normalized sections for (7.21), the two signed integral identities and the direct sum and cokernel comparisons at ordinary convergence. Fresh job 4883790, request d0c88fa787ed48f6b46686c32a42d116, snapshot 101af7ec5b078029db8ea081e6736da184ed8791e17ca1a3f7a1b31105f00f56. No build or replay cache hit. Both instance probes are definition projections of `SmoothPair`. Field diagnostics 4883653 on 14 declarations. Only `theorem_7_12` and `Rows.doubling` reach #26, #27 and #37. Explicit smoothness and generation hypotheses remain as indicated above. |
| AV10 | 0ae8abc19a | 5 | 50 | Left span containment to annihilator inclusion at every dominant character, surviving specialization AV, and regular real match. Fresh job 4883776, request 21e390a8f0e648289ef5aa824ffee3b0. Field checks 4883875 confirm that neither span_to_ideal nor singular_AV uses Duflo. The singular AV calculation also avoids twisting. |
| TY4 | 422c54a07f | 6 | 46 | Counting (4.2), (6.16)–(6.19) and 7.1–7.3, #79. The full imaginary sum, both directions of the coordinate tests, numbered translated strings, the determinant tags and the exact residual signature. Fresh CPU job 4883794, six requests. |
| AV11 | 873a8389da | 29 | 283 | Weyl invariance (#30) at its original specification by adjoint paths and traces. Root lattice integrality and generation (#68) from #28 and #43. All downstream targets of the two changed classes in this chapter are included. Fresh job 4883889, request c4468cb77c38450aace47be76d50ebd1. Diagnostics 4883928 on the four main applications confirm that only the orbit sum field remains in FiniteCharacters. |
| WD6 | 65596e0715 | 9 | 18 | Counting 2.4 and 2.7, #81 to #84. First ledger entries for the existing string operators, Jordan ranks and similarity, label family, principal strings and diagonal tests. This checks the prerequisites only. The comparison with arbitrary triples and the dual group is open. |
| TY5 | 7fc7c8e7f6 | 9 | 87 | Counting 4.2 and 7.1–7.3, #80. Numbered real tori, integral characters, exponentials, differentials and the full family classification by split signs. Fresh CPU jobs 4883902 and 4883926 with the corrected coordinate and sign proofs. |
| DB4 | bc4d5225 | 16 | 49 | Identified (6.5), proved the compact bound on a doubling chart and the twisted induction comparison at μ > 2\|ν\|−κ−m. Fresh job 4883983, request a11ee26d16854661a42101663ecfa941, snapshot ca6c84e1cbd8a5f3cf8130c722bd8ad7bdc431580e38b789e886689386fc33b2. No build or replay cache hit. Rechecked 12 DB3 declarations because the special comparison now factors through the general one and downstream modules depend on it. All 12 statement hashes and axiom lists agree. Field review 4883825 on 19 roots found no registered inputs for 6.7 or 7.5. The same three inputs occur in the two 7.12 results. |
| TY6 | c6d2735c94 | 7 | 77 | Counting 4.2, 6.1, (6.16)–(6.19) and 7.3, #90. The determinant cover, its unique exponential lift, genuine descent on whole families and the two-block criterion including odd and empty ranks. Fresh CPU job 4884060. |
| AV12 | eb50679e43 | 6 | 42 | [Regular output](../../CombUnipotent/Annihilator/Auxiliary.lean) and [summand formula](../../CombUnipotent/Annihilator/ProjectiveValue.lean) at any dominant input. The weight matrix factors through the transpose of the direct Verma matrix on distinct points. The full stabilizer sum still counts repetitions. Conditional on [the top column and block splittings](../../CombUnipotent/Annihilator/ProjectiveInput.lean), #85–#87, with the character inputs. Field review 4884108 found linkage and the top column in both computations, plus virtual orbit characters for cancellation. Fresh job 4884074, request 76358294c7de42aba0f219543cc4c2c7. |
| TY7 | aeb63a0987 | 9 | 68 | Counting 4.2, (4.5), (6.16) and 7.1–7.3, #92. Integral displacement, characterization by the full tensor law, action laws and transport of marks at the common central weight. Fresh CPU job 4884140 with the corrected reindexing and dependent action proofs. |
| WD7 | 54ce86d6e0 | 14 | 135 | Real symplectic double cover, the compact restriction, positive rank connectedness, two signs in rank zero and the action on any given space (#74). The product lift remains in #75. |
| WD8 | acd0e64eef | 6 | 26 | Counting 2.4 and (6.11), #81. Arbitrary complex triples with similar raising operators admit a simultaneous linear equivalence for the raising and neutral operators. The comparison of strings with diagrams remains in #82. |
| WD9 | 765e448e67 | 8 | 41 | Counting (6.19) and (6.23), #75. The real symplectic product on the given space lifts to a two-sheeted cover of the full block preimage with the diagonal sign kernel, including zero ranks. Cartan matching in (6.24) belongs to #15. |
| WD10 | 245e35083d | 6 | 34 | Counting 2.4 and 2.7, #82. Jordan power ranks, transpose convention and the neutral eigenbasis for an arbitrary triple. Rechecked four modules after removing the finiteness hypothesis for images and two because their original combined receipt went stale. Compare the dual exponential in #83 and #84. |
| AV13 | 00b71dbf41 | 5 | 41 | [Counting 3.12(i)–(iii)](../../CombUnipotent/Annihilator/ReverseOrder.lean), [3.17 and 3.18](../../CombUnipotent/Annihilator/CellIdeal.lean) and [3.19](../../CombUnipotent/Annihilator/CellOrder.lean) for every dominant weight. Conditional on the highest weight inputs. Field check 4884213 found the projective splitting (#86), live lift and column and linkage in the integral converse. Twisting and comparison enter for all cells. Duflo enters for surjectivity. The polynomial criterion is open. Fresh replay 4884163, request 97d784fd765c4b38bb8b1780d2461792. |
| DB5A | 762ed55d | 1 | 5 | The five new theorems combine THG with simultaneous signature witnesses and scalar unitarity. Fresh 4884189 / `7d8f2e4820464f09a94e9d55ba8e0c6b` on `85c07449dd32`, no build or replay hit. The five field checks on 4884067 used no registered input. This supersedes the earlier experiment 4884135 at 6192f330 because THG changed six files. No evidence from the old snapshot is counted. |
| TY8 | 729d73c24f | 6 | 54 | Counting 4.2, 6.1, (6.19) and 7.1–7.3, #96. Diagonal determinant, real and quaternionic centralizers of J on the lines, unitary isometries and full signature inverse images with the phase and deck maps. Fresh CPU job 4884217 after revising the diagonal range proof. |
| DB6 | 8970bd55 | 8 | 19 | Nonvanishing for every simple admitted character and reduction to pairwise separation. Fresh 4884207 / `560787e6ca964822890b577f8c5e9cc5` on `7ca93671a549`, no build or replay hit. The 15 field checks on 4884067 found no input for nonvanishing. The equivalences traverse constructed records with empty domains outside the stated pairs and characters. The remaining inputs to 7.9 are #27 and separation in #37. |
| DB7 | 6dd0087b | 3 | 9 | Measured integral triples on fixed Rallis rows and the filtered C* comparison for multiplicity-free marked sources. Fresh 4884304 / `0e283f0f9bb14884a04a51fbf6b19eff` on `3ec87d6656d8`, no build or replay hit. Seven field checks on 4884067 found only howeBilinear and characterIndependent in the specialization. ParabolicTransfer is an explicit geometric hypothesis (#17), separate from these recorded fields. |
| TY9 | 821fed17fb | 9 | 47 | Counting (4.3), (4.6), (6.19) and 7.1–7.3, #98. Arbitrary adapted bases, explicit linear and Hermitian changes of scale, signed transport and conjugation on both signature sheets. Fresh CPU job 4884322. |
| AV14 | ef9f43e767 | 6 | 33 | Regular simple bases and regular annihilator matching in 4.6–4.7 under #38, #85, #87 and the indicated highest weight inputs. Job 4884377, fresh request e718739bf380493387a44efa86c84f3e. Field check 4884434 found simultaneous and faithful for all three targets, only linkage among the Verma numbers for simple_at and positive_test, and no wall path for simple_at. The proof of regular_match uses both wall fields and all three Verma numbers. |
| WD11 | b80dd23c03 | 11 | 65 | Counting 2.4 and 2.7, #83. All admissible dual groups, form transport and exponential, including the simultaneous sign criterion in the quotient. Apply to the principal and given triples in #84. |
| TY10 | c75bc7a1fc | 6 | 42 | Counting (4.3), (4.6), (6.19) and 7.1–7.3, #104. Separation, recovery of the permutation, actual normalizer homomorphism, kernel, real Weyl quotient and restriction of the imaginary sign on all sheets. Fresh CPU job 4884421 after explicit conjugation and subgroup coercions. |
| WD12 | 8e9efd0aa9 | 8 | 52 | Counting 2.4 and 2.7, #84. Semisimple neutral halves, principal scalar, adjoint orbits and both parity tests for actual triples. Realize the triples for all nilpotents and identify the principal orbit in #110–#113. |
| WD13 | 452b580c86 | 2 | 12 | Counting 2.4 and 2.7, #110. Auxiliary classical structures preserving the specified dual form, Lie algebra and determinant restriction. Triple completion remains in #111. |
| TY11 | 69f0aa251e | 7 | 50 | Counting (4.3), (6.19) and 7.1–7.3, #106. Existence in arbitrary standard spaces, signed Gram basis, both directions of the signature test and conjugacy of the actual line subgroups. Fresh CPU jobs 4884502 and 4884632 after correcting the signature label and the coordinate comparisons. The last three declarations were retried after node storage filled during staging. |
| TY12 | 8fb0cd8a90 | 5 | 32 | Counting 4.2, (4.3) and 7.1–7.3, #114. Cartan subalgebras of the full endomorphism algebra in any finite dimension over an algebraically closed field, from the nilpotent self-normalizing predicate. Complex group centralizers for any representation. Fresh CPU job 4884632 with the corrected intersection proof. |
| AV15 | 9acd03533a | 5 | 45 | Counting 4.8, 4.10 and 4.12 on the coherent spaces via a common tensor summand and positivity. Conditional on the real and highest weight block inputs. The coefficient tuple separates without finiteness. The Cartan Euler maps of 4.11 remain open. Fresh job 4884493, request 615eed6ac8344c10a9e0f75e1db6400a. Field checks on the theorems in job 4884678 include the simultaneous, lifting, column and faithful paths for stability. |
| WD14 | 0a18f14595 | 3 | 9 | Counting 2.4 and 2.7, #111. Completion of every nilpotent at the given element on all ten dual models, including zero and both very even orbits. Principal orbit identification remains in #112. |
| TY13 | 129379ad47 | 4 | 26 | Counting Section 4.1 and 7.1–7.3, #121. Complexification and real intersection, normalizers, every upper central term, nilpotence and Cartan equivalence for any real form. Comparison with the bundled LieData convention. Fresh CPU job 4884782 after expanding scalar multiplication before simplification. |
| TY14 | 4b7e9e971b | 6 | 43 | Counting Sections 4.1, 6.1 and 7.1–7.3, #126. Matrix Lie algebras for both linear forms and every regular Hermitian form. Fixed spaces of conjugations, descent and conjugation by the actual groups. Group centralizers for arbitrary actions through linear automorphisms. Fresh CPU job 4884782. |
| WD15 | 2751366266 | 4 | 22 | Counting 2.4 and 2.7, #112. Principal triples, maximal ranks, conjugacy and relative Zariski openness on all dual models. Any dense orbit coincides with this orbit. The assertion does not assume density. |
| ATC1 | fe96912f72 | 2 | 4 | Counting 3.1–3.3. Ambient solvability criterion (#122) in both directions for every Lie subalgebra and the eigenfunctional lemma for nilpotent Lie algebra actions. Borel sign detection remains in #123. |
| DB8 | 9580c44c | 7 | 18 | Weak equality of the ordinary sum on normalized Rallis rows for arbitrary source multiplicities. The filtered residual proof uses the closure of the image. The two determinant tests use the full lift bounds. Fresh 4884568 / `f589c03b265c4ed59d6644b3eae15004` on `54dbcf1aac2b`, no build or replay hit. The 13 field checks on 4884067 found howeBilinear and characterIndependent only in Rows.weak_comparison. The parabolic transfer and upper bounds are explicit premises. |
| DB8A | 4c0e1a5c | 7 | 18 | Recheck DB8 because the vacuum proof in THJ changed the dependency NativeRallisTheorem and the construction of the concrete diagrams. Fresh 4884747 / `7d8b62fb7e5c49ecbe588add1662b2b4` on `3c74f72b406a`, no build or replay hit. With the same 13 theorem roots on 4884728, only Rows.weak_comparison reaches a registered field, characterIndependent. No bilinear Howe input remains. |
| DB9 | 2f4d6cd0 | 8 | 29 | JAMS 6.7 on every split space, from the compact alignment of a Siegel plane to (6.6) for all continuous normalized sections, including rank zero. Fresh 4884609 / `c504c8647b7a4b7b99500b33b3b31b16` on `451945413e79`, no build or replay hit. All 21 theorem probes on 4884467 returned no registered field. The conclusion uses the actual exponent hypothesis (6.5). |
| AV16 | dc68782a0d | 7 | 56 | Ordinary Verma inputs #99–#102 and the conditional corner identity for translation onto a wall. Unique central layer and adjoint finiteness proved. Fresh job 4884778, request bcef85b21c294364aa4ea3d8537a1d94. Field check 4884897 distinguishes filtration, image and kernel paths. The first two intermediate theorems still bind extra classes in this revision. |
| AV17 | 28eddf5cb9 | 9 | 35 | Counting 4.6 and 4.7 for simple pairs at every dominant point. Fresh job 4884959, request 92ee2fd386664f3d8f8b9496e8b7b7cf. The first two AV16 intermediate statements shed unused assumptions, so both and their consumer are included again. Field job 4885024 isolates #99–#102 for simple or zero and the independent block, lifting and column inputs for matching. |
| OC1 | f9252ab306 | 1 | 1 | Counting 3.3, #31. Separate a multiplicity-one orbit in any invariant finite multiset, including the empty lower support. Construction of extremal tensor modules remains open. |
| TY15 | 3f020a8ce9 | 5 | 33 | Counting 4.2, (4.3), (6.19) and 7.1–7.3, #127. Stable diagonal algebras, both directions of the adapted Cartan basis criterion, all real Cartan centralizers and their exact ranges and conjugacy on the linear and unitary groups and both signature sheets. Fresh CPU jobs 4884782 and 4884974 after the scalar and Hermitian pairing corrections and removal of a redundant tactic. |
| TY16 | 34b53ac2ab | 8 | 78 | Counting (4.1) and 7.1–7.3, #128. Maximal solvable Lie algebras containing the given diagonal, unique orderings in characteristic zero, derived ideals and the quotient isomorphism for every triangular algebra. Fresh CPU job 4884974 after the entry and order comparisons and explicit bracket types. |
| DB10 | cdbd9cef | 17 | 53 | Equality of traces on simple admitted actions is equivalent to a closed invariant graph with injective dense projections. Character independence is equivalent to surjectivity of injective intertwiners between such simples (#37, still open). Fresh 4884921 / `83e41d567b9b4b7a95255e195804e7c8` on `d451dc9ae139`, no build or replay hit. Of 46 probes on 4884892, 39 have empty paths. Seven traverse all 56 projections via the construction in Ordinary.support_iff. That equivalence fills the empty indices, proves additivity and leaves only independence. None of these seven takes an instance as an assumption. |
| WD16 | e1d93842ec | 4 | 22 | Counting 2.4 and 2.7, #113. Orbit tests without chosen triples, rows from the dimension and power kernels, and the even adjoint grading, including the converse for the covered unitary row. No extension to arbitrary connected groups in 2.5. |
| ATC2 | 653eaa3fa2 | 4 | 6 | The orthogonal complement of the derived Borel with the ambient Killing form and the opposite Cartan weight in the given Borel. This proves the sign alternative for all nonzero adjoint weights. Weyl transport remains in #43. |
| DCF1 | 639b1168cf | 1 | 2 | Opposite eigenspaces of any diagonalizable skew operator pair perfectly. No symmetry assumption on the form is needed. Cartan frames and orientations remain in #134. |
| AV18 | 586319f9e0 | 4 | 31 | One-ideal estimates for JAMS 3.6 and the weighted count in Counting 5.3. Fresh job 4885150, request bcb4e3ffadd0489c9dbe3521a6b10a44. The field checks in 4885235 trace the matrix test to simultaneous splitting and the wall rule. The bound adds the lifting input. Only the primitive-ideal corollary uses Duflo and twisting. No real cell classification or specialization to classical multiplicities is claimed. |
| WD17 | 3e4e341e1f | 8 | 43 | Counting (6.12) and the doubled coordinates of (6.16), #133. All finite complex triples, irreducible summands, neutral support, opposite parities, orthogonality and both block cosets. The orientation and signed conjugacy steps for Lemma 6.6 remain open. |
| DCF2 | f1aa89d0a2 | 4 | 9 | Diagonal multiplicities, paired reindexing with the zero line in odd dimension and a form correction preserving the skew operator. The prescribed Gram matrix and orientation remain in #134. |
| DB11 | c8e879a3 | 18 | 28 | Outside C* the scalar and iterated integral comparisons are injective with dense image and identify the compact-finite vectors. Generation on the scalar series suffices for both isomorphisms. With real transfer and the indicated source and measurement conditions, the direct cycle formulas need neither generation nor #37. Fresh 4885159 / `65b20b24223c4d2ab4840927bfb4916f` on `bb724827a727`, no build or replay hit. All 25 theorem probes on 4884892 had empty paths. |
| TY17 | 5cef0a599e | 8 | 87 | Counting (4.1), (6.8) and 7.1–7.3, #130. Reductivity, root spaces, positive roots and coroots, the complex flag, the ordered abelianization, inverse transpose, doubled differential and transport of the numberings. Fresh CPU jobs 4885088 and 4885141 after the adjoint and root calculations and the explicit dual projection type in the ordered map. |
| TY18 | d953ed4681 | 5 | 36 | Counting (4.2)–(4.3) and 7.1–7.3, #139. Matched partner involutions, reindexing of velocities and lifts, lattice products, shift on positive imaginary roots, full family equivalences and comparison at a common translate. Fresh CPU job 4885312 after the reindexing, sign and numbering checks. |
| OC2 | 28a2c5dc31 | 3 | 5 | Triangular elimination reduces orbit sums for any intermediate lattice to characters with a single leading orbit and a strictly decreasing natural rank. For finite W the averaged pairing sums to zero on each orbit. The extremal modules and rank are still needed. |
| DCF3 | eae0cb8a3f | 3 | 14 | A prescribed monomial Gram form is nondegenerate and skew-compatible for the paired list. A commuting isometry supplies the required basis including residual zero lines in the symmetric case. Assembly on dual models and orientation remain. |
| AV19 | bfeb1b1644 | 5 | 32 | Strict containment for PBW varieties at a prime ideal and for ordered left spans. Fresh job 4885265, request 147cebb70f0b40008c139fb7f95ab8bf. Field probes in 4885397 cover projective splitting, wall numbers, twisting and Verma multiplicities. The filtered prime step is unconditional. The orbit names still require 3.26. |
| DB12 | 3d16e052 | 9 | 19 | Real transfer on all charts is equivalent, under the source rank and analytic hypotheses, to one real cycle calculation per character (#17). The weak comparison uses source ranks even in C*. On marked sources the actual triples need #37 only when s = C*. Fresh 4885323 / `9e55cae727e948e69e1e9140fae63664` on `09742caecb0d`, no build or replay hit. The 18 theorem probes on 4885245 gave 17 empty paths. Only lemma_10_6_outputs reaches characterIndependent via Rows.strict. |
| AV20 | 4add1703a9 | 6 | 36 | Homogeneous powers on the Cartan, lattice interpolation, the Verma numerator in (3.10) and existence of a least nonzero degree. Fresh job 4885423, request 3bbb215603a94d5b9d06f90e762d2094. The fields reviewed in 4885472 include linkage for the numerator but no Verma numbers for right equivariance. |
| DB13 | 8dfd566d | 15 | 48 | Compact averages with a first moment bound give rapid decay of successive errors in the supremum norm. The lifted corrections converge in every seminorm. This reduces both direct Fréchet isomorphisms to concentration of one compact-finite section in each scalar series. Fresh 4885451 / `faf9c1451366472f968586cc761ba26b` on `c6fdc2d2123a`, no build or replay hit. All 33 theorem probes on 4885443 had empty paths. |
| DCF4 | c9e3c7c5f9 | 3 | 17 | Integral eigenbases yield Cartan frames on all ten actual dual models. The same frame diagonalizes the half-neutral operator from the row data. The flag order and single exchange are checked. The top wedge condition for even orthogonal frames is still open. |
| OC3 | ff721a1be2 | 2 | 3 | For finite W the averaged pairing is integral on any admissible lattice. Its orbit maximum gives a natural height attained by an actual translate. Strict decrease and the extremal modules remain. |
| AV21 | 0d472064e3 | 5 | 24 | Harmonicity in each variable of (3.10) and the equivalence between rank one and factorization with nonzero harmonic factors. Fresh job 4885490, request 788f7667dc7f410abfcbc1252a18ccce. Field probes in 4885506 use linkage for the supported orbit. The assertion of rank one still needs a cell calculation. |
| TY19 | a1460bfec0 | 7 | 73 | Counting (4.5), (6.9), (6.16), (6.22) and 7.1–7.3, #136. Ordered reflection group, intermediate lattice, parity subgroups, affine action and change of order in all ranks. The lattice is the specified integral image. Its interpretation via the ambient complex group is separate. Fresh CPU job 4885494 after the weight-space and parity checks. |
| AV22 | e4411d0f5c | 4 | 14 | Monotonicity on two-sided spans and recovery of the polynomial matrix on the entire Cartan space from regular dominant samples. Fresh job 4885535, request a69cb88e46cf410fb328120e7627d9be. Probes in 4885554 find translation and twisting on the support side, neither on recovery. Recovery does not assume density in central directions. |
| TY20 | a7aaf3a08b | 6 | 51 | Counting (4.1) and (4.3)–(4.6), 7.1–7.2, #146. Simultaneous matrix conjugacy of all three entries, quotient classification on the linear real forms, descent and stabilizer map with sign. Uniform parity, either constant compactness predicate. Fresh CPU job 4885512 after the conjugacy and quotient checks. |
| RG1 | a86b30bb9e | 3 | 6 | The raising-lowering composite is injective at weight two. Opposite roots bracket into the Cartan, both root spaces are lines and the normalized coroot is unique, with no added structural input. The Weyl group and stabilizer conclusions of #28 remain. |
| AV23 | d83765223d | 5 | 40 | Projection dimension in the Lie dual equals filtered growth on two-sided quotients. Coadjoint orbit and orbital slice definitions. The graded support of a highest weight generator lies in the orbital slice. Fresh job 4885566, request 8f0574c9d1cc40f6aaa7bf7a203108fd. No registered input. |
| OC4 | fa50176d19 | 2 | 2 | OrbitCharacters follows from finite W, a regular dominant lattice direction and an actual leading tensor in each orbit. Strict descent is verified for every nonempty positive-root difference. No character identity is assumed in the reduction. Existence of the modules is tracked in #155. |
| DB14 | 75d69cfd | 12 | 47 | Strict differentiability and Cayley coordinates give first order variation of scalar compact sections. The displacement is the real operator norm of the transverse block in any complex basis of the actual plane. Fresh 4885577 / `cb2c5823748f494b8325b6a7ce058fca` on `10c614e7b28c`, no build or replay hit. All 36 theorem probes on 4885443 had empty paths. |
| TY21 | 006b3b07ce | 5 | 34 | Counting §4.1 before (4.1) and 7.1–7.3, #152. Greatest compact subgroup of each coordinate torus and determinant cover, compact velocities and complex span in all ranks. Fresh CPU job 4885606 after the closedness, phase and span checks. |
| AV24 | 20fa351234 | 4 | 37 | Primitive orbit closure and constancy, strict half dimension, top components of cyclic supports. Fresh job 4885609, request f0dbaa1e0e25422285f5669f9a17bab6. In 4885629 the probes separate the primitive and geometric inputs (#140–#141) from the cyclic bound and negative word estimates (#142–#144). No Springer label is assumed. |
| DCF5 | 2a47b9f03b | 4 | 14 | All dual triples, normalized volumes and oriented half-neutral frames in types D and D*, including rank zero. Conjugacy remains in #135. |
| TY22 | 8732550280 | 6 | 47 | Counting (4.1) and (4.3)–(4.6), (6.19) and 7.3, #147. Unitary matrix conjugacy on both sheets, quotient, signature and parity tests, cross action and real Weyl isomorphism with sign. Uses the Hermitian sign predicate for compactness. Fresh CPU job 4885646. |
| DWM1 | 4522e8dc58 | 1 | 4 | Weight flags and virtual orbit sums conditional on finite dominant modules and root geometry. Neither hypothesis is discharged here. |
| AV25 | 689f6d76ab | 4 | 24 | The joint height bound follows from one positive Cartan direction, constructed using root geometry and the lattice. The general Leibniz lemma and endomorphism spectrum estimate have no registered inputs. Fresh job 4885642, request d7f084989b0d4a018393f83151e4eaaf. |
| DB15 | 9b443615 | 11 | 66 | The split torus lift controls the transverse block of each compact point after parabolic factorization. Complex determinants give the exact height ratio. A compact-finite polynomial detects the stabilizer. Fresh 4885677 / `6ad39a4c1b244986a25b307d56235c42` on `f81c0557db1c`, no build or replay hit. All 51 theorem probes on 4885443 had empty paths. |
| TY23 | 576ec8d3ac | 5 | 33 | Counting §4.1, §6.1 and 7.1–7.3, #158. Basis independence of the matrix topology, topological identifications of line centralizers and transport of greatest compact subgroups, with the original phase on the determinant sheet. Fresh CPU job 4885711 after the topology comparisons. |
| AV26 | b99d1b720b | 8 | 36 | Cyclic growth matches the original specification for every vector. The half dimension and top piece arguments supply the growth and height fields locally, requiring only negative generation and slices as registered inputs. The cell result uses orbit separation. Fresh job 4885684, request f271329c29c6478bb69d248eb3d372b8. Field review 4885781 includes paths through the supplied proofs. |
| TY24 | e5ee5460b9 | 6 | 46 | Counting (4.6), the right side of Theorem 4.5 and 7.1–7.3, #166. Cross orbit indices, arbitrary representatives, normalizer characters, induction and the four matrix orbit sums in uniform parity. Same compactness predicates as TY20 and TY22. Fresh CPU job 4885778 after checking the induction comparison. |
| AV27 | 1e2d6d3da8 | 5 | 28 | The Cartan weight formula is unconditional. Surjectivity of the canonical presentation transports negative generation to any quotient under the stated monomial basis hypothesis. Fresh job 4885799, request 0ab465a5f3e24830a36e249c5e111550. Field review 4885853 checks the basis projection in eigenbasis. |
| CC1 | a165cadc93 | 8 | 16 | Linear conjugacy including the covered quotient, signed permutations of paired frames, and the determinant of the centralizer with no zero weights. Special group assembly and the two blocks remain in #135. |
| DB16 | aaa92f52 | 11 | 51 | A compact-finite section with value one and its weighted variants exist for the actual scalar character. Fourth powers control phases in all six rows. A single polynomial weight bounds the normalized integrals below given a common neighbourhood and an upper bound. Fresh 4885802 / `d09a4775a11e4fa48c4336ec10c2cabc` on `f46987495e2f`, no build or replay hit. All 43 theorem probes on 4885443 had empty paths. |
| DWM2 | ed55ccff0d | 1 | 3 | Existence of a simple cyclic quotient iff the Verma ideal is proper for any parameter, with the Borel action on the generator. Finite dimension remains open. |
| AV28 | 5edf304bf1 | 4 | 18 | Weight projection and additivity are proved for an arbitrary eigenbasis. The root lattice assertion is reduced to negative generation without using a Verma basis or central separation. Fresh job 4886003, request 7e1cd4ef0dd9423e8ccbf2dfab398942. |
| DB17 | 04c4b5e5 | 12 | 42 | Scalar concentration holds in all six rows. Every joint comparison in 7.9(a)–(c) is a Fréchet isomorphism. The signed iterates in 7.12(a)–(c) give the full normalized direct sum for a SmoothPair on fixed blocks with the coefficient bound. Only (d) still uses #37. Fresh 4886062 / `04e905ecb8e84862a891c4d4d953aa6c` on `bc337182f200`, no build or replay hit. All 36 theorem probes on 4885800 had empty paths. |
| CC2 | 1ee8546b84 | 3 | 12 | Cartan conjugacy for all families, including half-neutral elements, quotient models and zeros. Even orthogonal frames require matching volume. Block orientations and the very even case remain in #135. |
| AV29 | 32d46fc43b | 4 | 22 | The top weight and injectivity use negative generation and a positive direction. With surjectivity and the root and centre theorems the ordering holds even in a singular orbit. Fresh job 4886154, request 42acaa4ab5fe4d84a9132650cfaffe8a. |
| TY25 | 03b7b3f74d | 6 | 49 | Counting §4.1, Definition 4.2, §6.1 and 7.1–7.3, #178. Irreducible actions modulo intertwining equivalence in finite dimension, actual character lines and tensor twists, all line centralizers, kernel phases and the Hausdorff comparison. Fresh CPU job 4886239 after introducing the action classes. |
| DB18 | d18e18b7 | 7 | 13 | The integral transpose in 7.9(d) exists on the entire scalar series. Its lower image is dense, its kernel is the closure of the upper image, and the sequence is exact on compact-finite vectors. For k = 2 it is an open quotient by the zero-mean space. Upper closedness and lower surjectivity for k > 2 are still outstanding independently of #37. Fresh 4886311 / `5a7cddbf1c92488392dddaa894b80b84` on `ef08f2a16677`, no build or replay hit. All 12 theorem probes on 4886113 had empty paths. |
| AV30 | 07ae9b92b7 | 6 | 35 | Finite root differences cancel the Kostant coefficients. The actual shifted simple character has numerator moments (3.10) at every regular dominant specialization. The translation, linkage, two basis inputs and #157 remain hypotheses. Fresh job 4886440, request 2ed8cd1f9df946b48cf92970077b8443. Field checks 4886512 on the same staged inputs, including monomials and the regular change of basis. Record 4886534. |
| CC3 | 37fcd19385 | 3 | 12 | Even rows force zero kernel and one sign change separates the two half-neutral lists. The corrected pairing and block sign hold for (6.13). Still to relate the actual ordered frames and construct both triples. |
| TY26 | 8dc1077089 | 7 | 30 | Counting §4.1 before (4.1), (4.2), (4.6) and 7.1–7.3, #169. Characterization of projected velocities from compact Cartan curves in each adapted basis, the lifted phase, complex span and the coroot test for every order. Fresh CPU job 4886055 after introducing the matrix derivative. |
| DWM3 | 88ae993570 | 4 | 8 | Cyclic simple quotients from a Verma word basis, finite dimension from a weight bound, and a basis retaining the generator. Requires #157 and the lower bound in #155. |
| TY27 | 2d23d8334c | 8 | 49 | Counting §4.1, Definition 4.2 and 7.1–7.3, #180. Scalar characters with the ray identities admit smooth local formulas on all components, the entrywise derivative at one and polynomial growth in entries and inverse entries. Includes every lattice translate and both phase sheets. Fresh CPU job 4886524 for the logarithm and bound arguments. |
| DB19 | 4b01484d | 27 | 91 | For 7.9(d) construct the reciprocal adjoint with dense range, inject the smaller sum in the reciprocal series and reduce strictness to closedness of two scalar images, one at k = 2. The reciprocal concentration proof shares the character estimates with DB17. The batch includes 50 new declarations and 41 earlier targets checked again after this dependency changed. Fresh 4886602 / `8bc6fa76484f440696011435b643755c` on `2086b07dbe58`, no build or replay hit. The 80 theorem probes on 4886324 had empty paths. |
| AV31 | b4ebf96ead | 6 | 35 | Define coordinate multidegrees, the graded cyclic input #175 and the polynomial Springer input #176. The order plus half the orbit dimension equals the number of positive roots under the basis inputs, #140, #141, #157 and #175. Twisting and root images give the two-sided bound. The proof of this bound has no Springer simplicity hypothesis. Fresh job 4886543, request 01a6ed8d0c49447b9f1435a3dfa5099d, record 4886679. Field checks 4886663 trace the slices, monomials and graded input. The word, height and growth projections come from local constructions. |
| AV32 | 651d3dfbe1 | 5 | 25 | Invariant pairings and right translates of a matrix coefficient detect its first degree. Fresh Slurm job 4886690, requests 085fdb3ee87248d8b2c4a2ea959c1e19 (24 declarations) and da6483aa01c848bbafc27949f68b8b7b (one generic stability helper omitted from the first list, same sources). Field paths 4886751. Records 4886814 and 4886815. |
| DB20 | acd6f0f2 | 7 | 40 | The scalar intertwiners of DB19 have a common compact realization. Countability of the simple subspaces gives scalar action, continuous Haar projections separate smooth vectors, and smooth division on nonzero components implies closed range. The division theorem is still needed. Fresh 4886779 / `a384efd0e8964cf6922b4e96e9a5fe13` on `5956264c112e`, no build or replay hit. All 30 theorem probes on 4886610 had empty paths. |
| AV33 | 175b7991bd | 6 | 28 | First constituent, polynomial Springer label and the orbit formula including singular primitive ideals, with the stated basis, order and geometric inputs. Duflo and wall comparison enter the primitive formula and are absent from the two-action cutoff. Fresh job 4886830, request f347a02f3e8f42a995d4c9f38fb87402. Field checks 4886864. Record 4886882. |
| AV34 | 1352363306 | 6 | 20 | Negative generation and linkage at the original named specifications. The inverse coefficient test supplies linkage from this proof. No ordered basis is required. The dimension estimate in this batch still takes a positive direction. Fresh job 4886897, request af7884a377164d19b6e1e138005b791f. Field checks 4887043 include the internally constructed inputs. Record 4887064. |
| WST1 | 50da1d1073 | 6 | 23 | Descent by a most negative simple wall, generation in the permutation group and the easy inclusion for the stabilizer. Arbitrarily many walls are allowed if each point has finitely many negative tests. Deletion and the converse are pending. |
| DB21 | 44697129 | 10 | 41 | At k = 2n compute the two compact recurrences including singular edges of the C* tube and bound division by a constant times (1 + ‖x‖)^n uniformly over all labels. Smooth realization for multipliers of this order suffices for strictness of 7.9(d) and is still open. Fresh 4887122 / `5a8fd0c0914747199f22f982f06f6c00` on `1971e7f7e64d`, no build or replay hit. Retry after 4886990 ran out of local disk space while extracting the seed before replay. All 29 theorem probes on 4886782 had empty paths. |
| AV35 | 0d600e1fbf | 5 | 21 | Positive direction and height bound at the original named statements. The dimension inequality is unconditional for the stated flag and generator. Slice dimension gives equality on an orbit closure. The leading-term application also needs the graded input. Fresh job 4887097, request 6802240adbbd4a7a8b8e9398343076c6. Field checks 4887268. Record 4887286. |
| RIM1 | 0ba2a5310b | 82 | 546 | Proved the Weyl action on all adjoint roots without inputs. Removed the RootImages class. Rechecked 543 prior declarations after the dependency change through Verma triangularity, including 71 changed types. Applications retain separate geometry, centre and twisting inputs. |
| RIM2 | 8ea4d9aeaa | 5 | 25 | Rechecked all 25 previously recorded declarations in five concurrent downstream modules from AV31 and AV33 after removing the RootImages assumption. No new registered input. Other registered inputs remain separate. |
| RLI1 | 411f628be4 | 6 | 6 | All positive roots on the full reductive Cartan have an inner Lie lift. Enveloping automorphisms and simple root denominators are proved. Localization remains in #69. |
| RG2 | 997e5f6783 | 5 | 11 | Proved finiteness on the full Cartan dual using the coroot transport and finite tuples of signed roots. RootGeometry still requires regularity, a dominant shift, freeness and integral stabilizers. |
| RG3 | 78f3d1853f | 4 | 9 | Proved regularity of the sum of positive roots and regular dominant root-lattice shifts for arbitrary complex weights. Freeness and integral stabilizers remain in RootGeometry. |
| RG4 | a5b59c9203 | 3 | 6 | Proved reducedness and separation of positive root directions by Cartan products. Freeness and the integral stabilizer in RootGeometry still need the wall action. |
| WST2 | 9043e5308a | 3 | 9 | Proved the stabilizer and regular freeness in the original group of permutations, using word deletion and finite descent. The comparison with affine reflections on the full weight space is in #28. |
| DB22 | 12fb8a6e | 17 | 57 | Prove a Haar projection bound, polynomial type dimension, rapid decay from compact frequencies and smooth synthesis by absolute convergence in every derivative. Strictness of 7.9(d) now reduces to realizing these frequencies. Fresh 4887324 / `f932d0ac4c0143469e15f59d771feda9` on `ac2800766a31`, no build or replay hit. All 45 theorem probes on 4887003 had empty paths. |
| CC4 | b9fad15163 | 7 | 30 | Proved the parity-frame comparison, volume identity for the ordered frame, and existence of a second triple of the same very even rows with distinct half-neutral class. The choice of block frames for arbitrary given data is treated separately. |
| AV36 | b18c8c2c42 | 6 | 18 | Classification for all weights, with definitional equality to Standards.Classification. A regular simple basis is constructed in the full block. The triangular list assumes a finite Weyl group and the centre theorem. The Verma basis still uses root geometry, the centre, orbit characters and the tensor identity. CPU job 4887489, request f130797164364c42834f0a0cc9cfda85. Field checks on the five main proofs in 4887561 found no paths to RootAndCentre, HighestCharacters, OrdinaryBasis, Lowering or HighestCategory. |
| DB23 | 9c055917 | 10 | 26 | Lift diagonal circles to the real cover, differentiate highest vectors with the determinant twist and prove 7.9(d) strictly on the smooth sections for every k. The all-row decomposition and the applications to 7.12 and 10.6 no longer use #37. The induced generation condition in 7.12(d) and the real induction hypothesis in 10.6 remain. Fresh 4887492 / `caf9b81a8fbb4dcf88f6b910dc5c2182` on `11c4d17eb586`, no build or replay hit. All 24 theorem probes on 4887325 had empty paths. |
| AV37 | 61197617ba | 5 | 25 | Proof of injectivity on the reductive Lie algebra by adjoint and scalar representations. The primitive coproduct then yields factorial top-degree tests on all words with arbitrary scalar shifts (#157), independently of a PBW basis. CPU job 4887489, request cc9153ce94bb4c978f01a820a144cb1d. |
| AV38 | b9aaa03097 | 4 | 17 | A basis of the enveloping algebra for any section of the multiset map and arbitrary scalar shifts (#157). Linear independence uses coefficient separation. The permutation argument records a lower bound on word length for later Borel calculations. CPU job 4887652, request c5ec7bbef578406289b66f7a88732b18. |
| TY28 | d3352cee68 | 7 | 21 | Counting §4.1 before (4.1) and Definition 4.2, #194. For topologically simple Hausdorff actions with a central compact subgroup deduce finite dimension from finite rank of compact convolution. Obtain finite rank from compact multiplicities on Fréchet spaces and classify simple commutative actions by continuous characters, including the converse and equivalence. Finite length without simplicity is #202. CPU jobs 4887292 and 4887648. |
| AV39 | 37aa7c47fa | 4 | 22 | The negative root vectors are independent modulo the Borel. A triangular PBW basis with shifted Borel generators makes the defining left ideal a subspace of the span of nonempty Borel tails (#157). CPU job 4887784, request cb5e7e7e766d421995f6d0ee18cfff6e. |
| TY29 | fad90b161d | 9 | 37 | Counting §4.1 before (4.2), #174. Prove the real tangent intersection and exclude nonzero real eigenvalues for compact subgroups in the real, quaternionic and unitary matrix models and both signature sheets. Apply to imaginary root pairs in #187. CPU jobs 4886752 and 4887781. |
| RG5 | 303b96c9df | 5 | 20 | Affine mirrors on the full dual, coroot signs, integral transport, recentering and root translations (#28) |
| RG6 | d979b7d445 | 6 | 17 | Real projections, shift bounds, scaled transport, finiteness and separation of complex wall tests (#28) |
| RG7 | d765f93f2b | 3 | 7 | Incident systems, integral stabilizer, regular freeness and all five root geometry properties for reductive flags (#28) |
| CC5 | 3bee549e3b | 2 | 8 | Stability under the operators, skew restriction, parity models and their actual triples in all form types (#135) |
| DB24 | a72c1adb | 11 | 13 | The compact restriction norm, matrix factor estimates, weak derivatives and dyadic comparison give closed image for injective maps from a Casselman–Wallach representation into the actual induced charts with Casselman–Wallach inducing space. No generation is required for this theorem. Application to the upper integral sum in 7.12(d) remains. Fresh 4887964 / `f018e30b6b8d4b9abf6faf561bb185c9` on `59fee796328c`, no build or replay hit. All 12 theorem probes on 4887645 had empty paths. |
| TY30 | 82b5df842e | 26 | 128 | Counting §4.1 before (4.1), (4.2) and Definition 4.2. The compact two-plane subgroup and phase-one lift (#177), the two positive root sums for arbitrary compact designation (#188), and the unique differential for all continuous torus and cover characters together with its coefficient test (#199). Complete the compact root and tensor-factor comparisons in #187 and #207. CPU jobs 4886752, 4886783, 4886881, 4887012, 4887527 and 4888010. |
| AV40 | 6a2b11cc4f | 3 | 18 | The ordinary Verma basis for every complex parameter and cyclic presentation, with a definitional check against Flag.Roots.VermaPBW, properness, simple quotients and the Verma denominator identity. The character interpretation of (3.10) and the order computation use the remaining basis and orbital inputs. CPU job 4887993, request 229f7c6475be41448a78ab567830d48e. Field checks in 4888102 trace the ordinary basis projection to the proved instance and show no such projection for verma_pbw or ordinary_delta. |
| AV41 | e4e0d9b3d5 | 5 | 24 | The cyclic basis descends to a spanning family for any highest quotient. Nonzero highest generators give proportional words, and the unique isomorphism between Verma realizations preserves every prescribed word. Generalized weight spaces are exact for maps with a scalar shift and weight multiplicities add along a series. CPU job 4888188, request 4bbf49ea25d8456799668a32a1b2b08f. No registered inputs. |
| CC6 | fc84add2be | 4 | 16 | Family labels, actual block triples, joined linear basis and an adjoint orbit test for half-neutral representatives (#135) |
| DB25 | 6a83d303 | 11 | 23 | The finite family action has both chain conditions. The actual signed iterated quotients therefore pass the closed image test after dividing out a kernel. Theorem 7.12(d) now gives the closed upper map and open surjection from the smaller full lifts without generation or #37. The smooth pair data on the fixed blocks remain. Fresh 4888186 / `5877db6ef84d4726ab707e4cd42e4126` on `88936adeb2c7`, no build or replay hit. All 18 theorem probes on 4887961 had empty paths. |
| AV42 | e23d01e73d | 6 | 22 | Change of tensor basis, Cartan local finiteness and a filtration by successive coordinates. The two filtrations compute the same multiplicities, including repeated weights. This part assumes only the specified local finiteness and discrete weights in the supplied system. CPU job 4888286, request 4071643d0b3242f7bd2e3ccf03113acd. |
| DWM4 | 36bc14d299 | 2 | 4 | Finiteness of simple highest quotients conditional only on stability of the weight set (#155) |
| DWM5 | 4579a41746 | 4 | 7 | Raising coefficients, primitive vectors, the full string and a nonvanishing opposite weight without finite dimensionality (#155) |
| DWM6 | fda4465301 | 2 | 3 | Iterated commutator and algebra stability, and reversal of the root string relations (#155) |
| DWM7 | ca9337a995 | 1 | 3 | Local nilpotence on simple differentiated modules from a single nonzero locally nilpotent vector (#155) |
| DWM8 | bd8f588c46 | 1 | 4 | Off-diagonal positive roots on a simple string, with the original Borel projection and Verma relations (#155) |
| DWM9 | 6867747df1 | 3 | 3 | Cyclicity in simple representations, the generalized zero eigenspace and preservation by generating involutions (#155) |
| AV43 | 106533b377 | 9 | 33 | The tensor identity at all weights matches Standards.TensorIdentity. Injectivity of formal characters gives the character algebra action. Verma coherence uses the centre orbit criterion, regular evaluation also uses orbit characters. The 33 checks include TensorFlag and its two dependent modules after changing the spelling of Products.prefix for the blueprint index. CPU job 4888382, request f5d1d618e27f4e9780869f1d210a1c20. Field checks 4888470 identify the proved monomial input and no assumed HighestCharacters. |
| DB26 | 89909a21 | 15 | 43 | Differential cofinality and weighted averages give a K-invariant continuous Hilbert norm with exact translation cost dominating any prescribed continuous seminorm up to a scalar on a Casselman–Wallach source. A common paired realization and the compact derivative topology in SmoothPair remain. Fresh 4888400 / `74917442008a4cc38e99ce77a22d3057` on `5f718688448d`, no build or replay hit. All 32 theorem probes on 4888173 had empty paths. |
| AV44 | d6e3892629 | 2 | 9 | Construct and identify the unique infinitesimal character of every normalized Verma presentation. CentreTheorem is equivalent to CentreOrbits. The highest character inputs reduce to this orbit criterion, the coherent basis also needs orbit characters. CPU job 4888546, request 8ff9d5f3cf734c95be302f3affaa4f57. |
| TY31 | 7def880b8e | 7 | 26 | Counting §4.1 before (4.1) and (4.2), §7.1 (#187). The opposite root spaces have a common compact subgroup precisely for quaternionic exchanged lines or equal-sign unitary singles, including both signature sheets. The real and opposite-sign obstructions use the real direction with eigenvalue one in a rescaled basis. The tests are restricted to imaginary pairs. Applying them to the full parameter identity remains open. CPU jobs 4888211, 4888418 and 4888560. The Hermitian calculation was rechecked after supplying the implicit rank in the skew symmetry lemma. |
| CC7 | 9dc2c863c8 | 9 | 25 | C-6.6, #135 and #10. Compatible ambient frames exist for all prescribed factor frames. Simultaneous lists characterize all three half-neutral classes with the exterior product condition in even orthogonal dimension. Thirteen new declarations and twelve rechecked after replacing the duplicate stability proof by Neutral.sum_stable. Block ranks are specified here. All nine modules replayed afresh. |
| DB27 | 05bcbb4a | 15 | 37 | The signed Casimir is bounded in a suitable Hilbert majorant. Polarization and the local translation cost bound each noncompact first derivative by the original norm and the compact Laplacian. The dual norm inherits the bounds whenever the pairing is realized. Constructing that realization and comparing the full topologies remain. Fresh 4888639 / `7e4ab2b60ec443c5b837ba40f2ee8c58` on `819df32de80d`, no build or replay hit. All 32 theorem probes on 4888516 had empty paths. |
| AV45 | fa611a48de | 3 | 14 | A small exhaustive skeleton of simple highest weight modules indexed by all complex weights. Local Borel finiteness of cyclic highest quotients, construction of standard presentations from composition series and uniqueness of the label multiset by generalized characters. Existence of series remains in #32. CPU job 4888626, request fb23acdee1c0497b8cec896121bebb5e. |
| CC8 | 767ffeecc8 | 5 | 5 | C-6.6, #10. The even strings have even total dimension. Both ranks exist in (6.12) for every dual model and triple, including zero summands and the quaternionic linear case. All five modules replayed afresh. |
| DB28 | b2fdcc15 | 13 | 33 | Finite compact words recover the full topology by commuting first derivatives through compact products. The dense Hilbert embedding bounds the pairing. Given the vector representatives on the second side, density and both topologies follow. Constructing the representatives remains. Fresh 4888739 / `e4bcfe23325949f0963643b9d99b884f` on `da54a7a8a971`, no build or replay hit. All 30 theorem probes on 4888735 had empty paths. |
| TY32 | b600bfd5c4 | 13 | 63 | Counting §4.1 before (4.1), Definition 4.2 and §6.1. The complex diagonal monomials are classified by integral exponents. Their transpose-inverse derivatives and pullbacks to the matrix line groups include the trivial deck sign (#207, 6 modules, 43 declarations). Compact Haar probability, continuity of inversion and the scalar theorem for simple admissible actions are specialized to the actual compact maps (#217, 7 modules, 20 declarations). The finite-length and family comparisons remain separate. CPU jobs 4888211 and 4888727. Revised sheet type names and theorem binders were rechecked after elaboration errors. |
| AV46 | 4ebf4a02df | 4 | 12 | Finite length of each Verma module under the centre orbit criterion. Every strict subquotient has a highest vector and one of finitely many weights detects each strict interval by projection. CPU job 4888788, request a090a7353453440d94dde1e70aeab52c. |
| WD18 | 80eac0e2f3 | 6 | 10 | C-6.6 (C04), #10. Actual dominant representatives exist with the two metaplectic choices in positive good rank. Every allowed pair yields a dominant concatenation conjugate to H/2 in the given dual group. All ten families, including empty summands. Six modules replayed afresh with no registered inputs. |
| DB29 | 6a6c3c5c | 9 | 11 | Riesz representation removes SmoothPair in 7.5 on charts, 7.12 for every prescribed split with κ > 0, and the reductions of 10.6. Lemma 7.8 holds on all native classical groups including nongenuine pairs. The equal-size split, general charts, general real reductive groups in 7.8 and the cycle inputs of 10.6 remain. Fresh 4888882 / `ea97ad6b630c4730815602dd57b0a92e` on `015ea9ee8590`, no build or replay hit. All 11 theorem probes on 4888735 had empty paths. |
| DWM10 | 97e704f2d3 | 6 | 8 | The Borel span yields all Verma relations for a singular vector of weight μ at parameter μ+ρ. The actual root pair supplies the string commutators. The natural top value, strict descent and simultaneous weight shift hold without assuming finite dimension of the quotient. Fresh replay of six modules. |
| AV47 | 16a12323b4 | 4 | 10 | Under the centre orbit criterion, every finitely generated Borel locally finite module has finite length. Label each simple interval and obtain composition series in any presentation. This proves HighestExistence conditional on #29. CPU job 4889085, request 89dba4f92b3d4a75b63984fcb1dc03d5. |
| TY33 | caf2114981 | 4 | 27 | Counting §4.1 and Definition 4.2, part of #9. For #221 the tensor product, coefficient derivative and central action tests on finite-dimensional irreducible classes are independent of the representatives. The two-way comparison with scalar families transports all tests under any group isomorphism, for every translate and rank. The differential and tensor data remain parameters. Identification on the actual line groups and the analytic comparison remain open. Job 4889159 passed fresh replay after resolving a name collision in the import context. The earlier build failed before replay. Ledger job 4889236 found no pending targets. |
| RG8 | 4a70def380 | 179 | 984 | Fresh replay after replacing the geometry projection with Flag.Roots.root_geometry and moving RootImages to break an import cycle (#28, #43). Includes both shifts, highest weight restriction, ordinary simple generation, ideal_stable and Lemma 3.19 (#68), plus the newly affected AV47 composition series. All prior statement specifications retained. RootAndCentre now supplies only CentreOrbits. The remaining translation, category and twisting inputs are separate. |
| TY34 | fb84af96fe | 11 | 41 | Counting §4.1 before (4.1) and Definition 4.2, JAMS p. 5. For #202 finite length of compact finite vectors on finitely many directions implies finite dimension for Fréchet actions with central compact image and continuous inverse compact orbits under the stated measure hypotheses. Simplicity is needed only for the line conclusion. For #216 continuous character lines admit unique weak derivatives on any one-parameter paths and have finite length, with explicit diagonal values on both tori. Smoothness and growth are separate. Jobs 4888205 and 4889079 passed fresh replay. Earlier builds stopped before replay on scratch exhaustion, then proof errors including stability of the whole finite space. The final source comparison used the integrated tree. Ledger job 4889308 found no pending targets. |
| DWM12 | b913ef2cfd | 5 | 7 | DWM11 and DWM12. Termination and local nilpotence in the simple highest quotient, integral weight differences and reduction to simple reflections (#155, #31). Includes fresh rechecks of the four DWM11 results after RG8 changed their dependencies. Does not yet assert Weyl stability or finite dimensionality. |
| WL1 | 8b3884fc6c | 1 | 3 | The wall test, a minimizing Weyl representative on every fibre, and its sign on vanishing integral simple roots (#47). Fresh checks use the proved geometry after RG8. Uniqueness at a dominant shift and the column identity (#48) are separate. |
| WL2 | 0fc5e5f918 | 3 | 3 | Pairing test at dominant shifts, cyclic sums and generic regular perturbation for arbitrary complex weights (#47). Fresh production replays after correcting an extra variable keyword in the draft binders. Uniqueness of the surviving lift remains separate. |
| TY35 | 86b1b02d88 | 6 | 24 | Counting (4.2), Definition 4.2 and §6. For #220 the common compact subgroup test is used only on imaginary pairs. Both ambient sums and the shifted differential are computed on real, quaternionic, unitary and lifted line groups. The character iff holds for arbitrary doubled integral weights, orders and translates. The comparison of entire families and the analytic lattice remain open. Jobs 4888727 and 4889336 passed fresh replay. Earlier builds stopped before replay on a missing basis argument and the qualification of the lifted weight. Ledger job 4889463 found no pending targets. |
| AV48 | cb53a30b1c | 6 | 25 | Tensor existence and the character action at the original TensorExistence specification. Transfer to finite representatives, matrix coproduct, finite generation and local Borel finiteness. HighestCategory follows from the centre orbit criterion. Rechecked following #28. CPU job 4889389, request 521219f5a24e45bdb30f01154ed26612. Field paths on job 4889433 for HighestCategory, HighestCharacters, RootAndCentre and OrdinaryBasis. |
| DB30 | 5d81b186 | 16 | 53 | All nonnegative residual ranks admit both integral presentations, direct comparison and the C* quotient on the prescribed blocks given the scalar realization on their flag. The two embeddings and ambient representations are unchanged. The flag transport remains. Fresh 4889277 / `f67680f31bdb46d686ea806d8ef3f7f1` on `1079debf6177`, no build or replay hit. All 30 theorem probes on 4889141 had empty paths after rebuilding the Mathlib dependencies missing in 4889082. |
| DWM13 | a7db6aae03 | 3 | 5 | Reflection stability for all integral dominant highest weights, finite dimension of the simple quotient, a simultaneous Cartan eigenbasis, its flag and the equivalent exhaustive tensor representative (#155). No postulated module, centre criterion or orbit character input. Includes rank zero and arbitrary central component. |
| TY36 | 951ebfeea7 | 5 | 40 | Counting §4.1, p. 29 and Definition 4.2. For #240 the actual quotient of simple topological actions is identified with continuous algebraic classes whenever the simple objects have finite dimension and continuous orbits and the category contains all continuous lines. The comparison respects inclusions. A nonzero continuous intertwiner detects equality in either direction. This applies under the compact hypotheses for admissible Fréchet actions. The family and finite-length specializations remain separate. CPU job 4889388 passed fresh replay. The initial build failed before replay, and the reduced build exposed the missing setoid argument. The two final batches have disjoint targets. Ledger job 4889565 found no pending targets. |
| DB31 | 65f4f2ea | 11 | 32 | Theorem 7.12(a)–(d) for every prescribed (7.20) split with k ≥ 2 and κ ≥ 0. Compact conjugation identifies the normalized scalar factors, deck signs and all smooth sections. Both embeddings are preserved, with the residual open quotient from the smaller full lifts also at k = 2. No external input remains in 7.12. Fresh 4889471 / `87bceb931bcf4d8abc2ea5f2b3073c84` on `2aac5e184fcf`, no build or replay hit. All 24 theorem probes on 4889276 had empty paths. |
| WL3 | f391ba626e | 2 | 3 | Transport of vanishing roots with signs and propagation from integral simples to the full vanishing subsystem at a dominant shift (#47). No realness or regularity assumption on the shifted weight. Stabilizer uniqueness is separate. |
| AV49 | 1d1feb6daa | 4 | 18 | Simple reflections reverse only their own positive root. The rho shift and polynomial dependence of the Verma central character along any complex line are proved without the orbit criterion. CPU job 4889513, request c038933c2d33411985ad3011d5bf2ea4. |
| TOP1 | d24ee7e7b5 | 3 | 3 | Highest line count at every parameter and strict pairing for a different constituent. The integral orbit claim assumes CentreOrbits (#29). The dominant orbit bound and its tensor column application remain in #85. |
| AV50 | 4bf21108c4 | 3 | 8 | Singular vectors, integral reflection and full shifted Weyl invariance via polynomial interpolation. This direction is independent of orbit separation and finite character existence. CPU job 4889753, request 1e3049f1ec9b4cbf85bc904a30e63d8f. |
| OC5 | 1647038729 | 3 | 3 | Distinct orbit sums for every allowed lattice, membership in the character subalgebra and a virtual shift for arbitrary invariant coefficient actions (#31). Uses proved root geometry and finite highest weight quotients. Removal of the old registered input is tracked separately. |
| WL4 | abb605f8b9 | 3 | 4 | A sign-preserving stabilizer fixes a regular perturbation. The unique live label and Standards.wall_lift are proved at every dominant shift (#47), without a column assumption. Replacement of the old lifting field in applications is checked separately. |
| TY37 | eca9f0e9f0 | 3 | 27 | Counting §4.1, Definition 4.2 and (6.8)–(6.9). For #239 the chart for any order and doubled integral origin identifies all points of the specified coset with integer translates. It computes changes of origin and flag order, the parity stabilizer action and transport in both directions for any tensor relation and weight test. The comparison with the analytic lattice and the identification of actual family factors remain separate. CPU 4889910. The first build stopped before replay on two unreduced applications in the change of origin. The corrected sources passed. The merge changed LocalAssumptions and imported additional duality modules. CPU 4890221 rechecked the updated dependencies and all three project modules with fresh kernel replay and only the standard axioms. |
| TY38 | 176bfa07d6 | 4 | 32 | Counting §4, p. 28 and (6.8)–(6.9). For #245 each integral diagonal label in each order is realized on a nonzero basis vector of a finite-dimensional representation of the full complex general linear group. All its coefficients belong to the algebra generated by entries and inverse entries. The empty word covers rank zero. The compatibility of its derived action with Integrates and WeightsOf is separate. CPU 4890426. Builds stopped before replay on an unavailable finite basis lemma and the obsolete zero branch of tensor induction. The corrected modules passed fresh kernel replay with only standard axioms. |
| AV51 | c5bc8278a1 | 13 | 64 | Invariant form on a reductive flag, Cartan projection and coroot span, central traces of powers, leading PBW symbol, trace moments with multiplicity. Rechecked with the updated global input file. CPU job 4890060, request 3b235af92158429bb8ef4b8a6b7c0e67. Field paths on job 4890726 for LocalAssumptions, RootAndCentre and FiniteCharacters. |
| FP1 | 51327d84f5 | 3 | 15 | For every real setting, model the joint action of the enveloping algebra and all of K by a free algebra. Stability, simplicity and isomorphism agree with the pair conditions. Cyclic relations give exhaustive distinct simple labels. Finite length and block finiteness remain open (C-4.1, #41). |
| FP2 | 24e80e188f | 2 | 7 | For equivariant layer maps over a complex algebra, equal kernels give equivalent targets. Kernels of simple quotients of the same domain agree when comparable. Otherwise restriction to each competing kernel is onto with kernel the intersection. No chain condition is assumed (C-4.1, #41). |
| FP3 | 9c0c6f0262 | 1 | 2 | Jordan–Hölder for the actual Wall.Series over any complex algebra. Move an arbitrary simple quotient to the end and compare series by permutation for pairwise inequivalent simple targets. Application to full pair filtrations and existence of series are separate (C-4.1, #41). |
| TOP2 | 18b0340c0d | 2 | 2 | Top column at any integral Weyl orbit maximum under the centre criterion. For all regular dominant parameters it suffices to have the orbit inequality tested on regular dominant root lattice directions. The orbit bound (#102), centre separation (#29) and removal of VermaTop in the tensor calculation remain outstanding (C-3.19, #85). |
| AV52 | f206956a0a | 9 | 25 | Orbit sums on the root lattice, polarization, central and mixed moments, interpolation on two finite orbits and the full CentreTheorem and CentreOrbits specifications. Fresh job 4890840, request 4c87836e8a584d0c958e69b0a3b9158d. Job 4890940 checked three keys against the four character classes and LocalAssumptions. |
| TY39 | f20d4459bd | 4 | 23 | Counting §4, p. 28 and (6.8)–(6.9). For #256 the complex differential on smooth real tests is unique and obeys the sum, product and left translation formulas. If endomorphisms represent all coefficient differentials of a representation they define a real Lie action, without a dimension or nonzero condition. Existence and complex linearity on the matrix group remain separate. CPU 4890882. Earlier builds stopped before replay on the application of real tests and the argument order of left translation. The corrected files passed fresh kernel replay with only standard axioms. |
| FP4 | bd23352b4a | 2 | 5 | For every real setting, extend each filtered layer to the joint algebra and recover it by restriction, retaining the full compact action. PairSeries.joint_iff and RealLabels.perm supply uniqueness of composition lists up to permutation on every subspace. Existence of finite series and block finiteness remain (C-4.1, #41). |
| AV53 | aa68fb63f6 | 2 | 14 | HighestExistence, common Verma and tensor realizations, Triangular, the Verma basis and regular evaluation, nested restriction with both actions in Counting 3.4. Fresh job 4890999, request f7c48975b3d34b93955b0b3ff5f813ea. Job 4891021 traced six structures. All centre, orbit, tensor, classification and triangularity projections in the applications are supplied by the local proof terms, with no VermaNumbers input. |
| DBZ | a0e88549 | 68 | 287 | Theorem 7.5 and Lemmas 7.6 and 7.7 hold for the original block maps on the full split range of Section 7.2, including κ = 0, with the strict exponent inequality, both required genuine signs, the normalized vector model, the open quotient and both vanishing tests. The general reductive case of 7.8 and the cycle computation for 10.6 remain. Fresh 4891205 / `1191d23c9ed542cd91c505b3521224f4` on `27ed7b18cb82`, no build or replay hit. All 211 theorem paths on 4891199 were empty. The change to `LocalAssumptions` in 0acc78df required rechecking the earlier split and character blocks. This batch supersedes 4889763 / `f3cc4584814b4eb38d6cfbba5459b749` on `084acd71dd9f` and 4889949 / `e4bae975d7064141b5ac0769f93db0cc` on `5c2811b72aa9`. |
| TY40 | 58a1c4f6fc | 4 | 23 | Counting Definition 4.2, p. 29. For #257, arbitrary tensor, differential and scalar data on simple topological classes give precisely the algebraic class families for a commutative group under ClassConditions and automatic continuity. The inverse uses continuous lines. Inclusions preserve the family and ordinary and lifted weight tests in coordinates with continuous inverse give regularity on every translate. The actual matrix arrays and conjugacy comparison remain separate. CPU 4891249 passed fresh kernel replay with only standard axioms. |
| DB36 | 7f43ae05 | 9 | 58 | For Lemma 7.8 the signed trace pairing and local matrix chart give contraction of the common characteristic zeros without global injectivity. Representation estimates outside the classical groups remain. Six elementary trace and dual basis proofs in 03de46ed were translated by Kimi Code with FormalGeyser and reviewed. The cyclic variation identity was corrected directly. Fresh 4891262 / `430bad9da4aa4299b35966a5e64a49ef` on `a1e0ebb93323`, no build or replay hit. All 43 theorem paths on 4891199 were empty. |
| AV54 | 0668152575 | 9 | 28 | Real pairing on integral chambers, strict nearest point, the extremal weight with multiplicity one, Isolating and its projected tensor consequences. Job 4891323, request 5cbaf5f580d5462193db5e9135a3e4ef. Job 4891420 checked five classes. The real simple-or-zero application supplies the extremal input locally and still uses the ordinary Verma filtration, annihilator and finite endomorphism assertions. |
| TY41 | 8bf55282af | 3 | 15 | Counting §4, p. 28 and (6.8)–(6.9), p. 42. For #244 each occurrence of a triangular weight has a unique integral label if the complex torus action on that fibre differentiates on each coordinate exponential to its corresponding generator. The restriction from the general linear group is included. No simultaneous diagonalization or distinctness assumption is needed. Identifying the paths of a RealSetting and the reverse implication remain separate. CPU 4890984. A build stopped before replay on a nonexistent finite basis lemma. The corrected modules passed fresh kernel replay with only standard axioms. |
| TY42 | b84561fdb5 | 5 | 36 | Counting Definition 4.2, p. 29 and the genuine convention on p. 39. For #251, at every doubled origin and numbering, class families on real or quaternionic linear frames, unitary frames and both unitary sheets give the ordinary or genuine families. The equivalences compute the character, inverse line and action on each representative at every translate. No parameter existence is assumed. The whole weight coset, topological specialization and conjugacy remain separate. CPU 4890186 passed before LocalAssumptions and seven imported files changed. CPU 4891144 passed fresh kernel replay against the updated dependencies with only standard axioms. |
| AV55 | 02cc3feb7b | 4 | 11 | Regular translation at its original specification for every integral displacement, simultaneous regular simple values and uniqueness (3.5), and constancy of all direct entries. Fresh job 4891509, request 82924260ae4d4e9faff379e1f9a87483. Replay record 4891579. In 4891555 all four final declarations use proved instances for the centre, highest weight and finite characters, with no external class binders. No Verma numbers or extremal weight input remains. The separate block comparison is #46. |
| DB37 | f12d5692 | 9 | 52 | For Lemma 7.8 the Cartan length gives an integrable weight. Finite length yields admissibility, two chain conditions, central polynomials and trace equations. The model and its CW conditions are explicit. The general comparison remains. FormalGeyser with Kimi Code translated the eight reviewed covering and summability lemmas in 4c72af5b. Fresh 4891575 / `f485c56d7a2a4c2481074fe5487bdbde` on `f4b07ed816d3`, no build or replay hit. All 40 theorem paths on 4891380 were empty. |
| AV56 | 6ee916ddcb | 4 | 20 | A single positive root difference detects a finite linear combination of simple characters. The reflected Verma difference uses partitions omitting that simple root. Weight bases descend and pull back, and composition series in a diagonal module with discrete constituents have finite additive weight dimensions. No external class hypotheses. Fresh job 4891584, request 2e6ad4473a154a98bae4a44a3bb9638c. Replay record 4891649. The localized four-term complex is still to be compared with these differences in #70 and #71. |
| AV57 | 3cbfc34800 | 5 | 18 | Ore sets from finite adjoint paths, root localization of every differentiated module, torsion and restricted ranks. No invertibility or nonzero hypothesis on the original action. The 13 [Kimi translations](annihilator_authors.tsv) in 490238e08 passed trial checks 4891421, 4891652 and 4891655. GPT supplied statements, mathematical arguments, the Ore instance and its application. Fresh production job 4891666, request 784bb3cfd98c4b5aa4af28550df3f6cb. Replay record 4891700. Twisted subquotient series of this localization remain in #69. |
| TY43 | 50c6e14a4e | 9 | 39 | Counting v4 §4, p. 28 and (6.8)–(6.9), p. 42. For #281 the scalar hypothesis factors each coefficient differential through a complex linear form on a real Lie quotient. In finite dimension it is equivalent to the existence of a unique complex Lie action inducing all these differentials. The map may have a kernel and the space may be zero. For #282 any real smooth path from the complex plane through the identity yields a real linear map into left invariant derivations on all real smooth tests. The partial derivative was checked again after explicitly comparing tangent coordinates. The remaining path modules use the verified statement. No input beyond the standard axioms. Proving the defining entry derivatives and identifying the axis velocities in the matrix setting are separate obligations. |
| CW5 | c210972dbf | 236 | 1158 | Fresh checks after eliminating FiniteCharacters, WallNumbers.lifting and VermaNumbers.linkage (#31, #47, #44), including the revised highest category, trace applications and extremal tensors. All affected recorded targets and their statement checks were retained except retired declarations. The initial 1025 checks were extended by 78 in a frozen project compared with its source, then 38 and 17 as main advanced. Field review of 19 theorems finds WallNumbers.column in 3.15 and 3.19 and VermaNumbers.comparison in 3.19. The centre field has a proved supplier (#29). Other translation and cell inputs remain. |
| FP5 | c6d6ac85b0 | 3 | 11 | Transport of pair series, generalized character blocks and FiniteReal between arbitrary exhaustive label families. RealExistence reduces to FiniteReal on the constructed family. Existence of finite series and finiteness of each block remain open. |
| FP5R | d576dd04cd | 2 | 10 | Fresh checks after CW5 changed the Scalar and RealPermutation dependencies. All ten affected FP5 declarations were replayed. PairTrans is independent. The general existence problem remains open. |
| FP6 | 133eb32c76 | 3 | 3 | Finite length from a finite-dimensional subspace detecting every proper interval, explicit simple layers and labelled series from covers for arbitrary complex algebras. The real application needs descent of the two actions and a detecting subspace. |
| DUF1 | b66c8b50db | 2 | 5 | For every central parameter, a simple witness containing a nonzero finite Borel-stable subspace has the annihilator of a labelled head in that Weyl orbit. The existence of such witnesses for arbitrary primitive ideals is open. |
| DUF2 | fb4a9d903f | 4 | 11 | Primitive ideals of finite complex codimension and arbitrary primitive ideals in the abelian case, over every parameter. The five DUF1 declarations were checked again because CW5 changed the imported scalar and centre proofs. Unrestricted Duflo remains open. |
| DUF4 | 1c6d0f2d2e | 3 | 7 | The Duflo statement at every parameter is equivalent to existence of a simple witness with a nonzero finite Borel space at each primitive ideal. The image of the surviving map at a dominant parameter is exactly the primitive ideals with such a witness. The existence problem remains open. |
| FP7 | 3ecac07a9f | 2 | 3 | Every layer inherits operator relations. The compact differential test passes to any joint factor by extension of the functional. Finite-dimensional modules have a finite generating set. Admissibility for arbitrary quotients remains to be verified. |
| FP8 | 12f62673de | 2 | 6 | Both descended actions and their compatibility on arbitrary joint layers. Every finite-dimensional layer is the joint module of an actual Harish-Chandra pair, preserving simplicity. Arbitrary infinite-dimensional layers still require admissibility and finite generation. |
| CW6 | 6ac83477c8 | 5 | 13 | Newly imported highest-weight translation and associated-cycle applications after CW5, including positive_translation, regular_translation, eq_3_5_full and the real lift admissibility result. The obsolete character instance was removed. The two AC targets passed in a fresh frozen project after a dependency build failed on the original node. The checked snapshot agrees with the merged sources. |
| CW7 | 8c25ccd502 | 4 | 20 | The four character and weight modules added concurrently with CW6 now depend on the revised character imports. All 20 recorded declarations received fresh checks. No further targets were affected by the root localization additions. The wall column and comparison inputs remain in use. |
| TOP3 | f28a99bde1 | 7 | 8 | The full top column at every regular dominant weight, from the proved centre and strict ascent in an independent integral direction. Three earlier results were rechecked after removing the TopTensor import and making ProjectiveInput explicit. The tensor applications still require migration from VermaTop. |
| FP9 | 185280124b | 2 | 4 | Every finite-dimensional real pair, including the zero pair, has a series for any exhaustive set of simple representatives. The general algebra criterion uses a finite test space and labelling of the simple layers. No assertion of general block finiteness. |
| DB38 | 7057bf2b | 14 | 46 | For Lemma 7.8 rescaling gives the polynomial estimate. Cofinality and the graph norm give a dense Hilbert realization with bounded Casimir, including the transpose identity. Recovery of both topologies remains. Five reviewed FormalGeyser translations by Kimi Code are in 806bd475. Fresh 4891717 / `953450fbc5dc4398ba9502a1b52ab9cd` on `ad739e2fda79`, no build or replay hit. All 38 theorem paths on 4891654 were empty. |
| DUF5 | 352d346af6 | 4 | 6 | The surviving Weyl representative of a simple real pair at any dominant parameter is equivalent to a Borel witness. It exists for finite-codimension annihilators, finite-dimensional pairs and abelian Lie algebras. This does not settle unrestricted Duflo or the integral comparison. |
| DB39 | c65f9fd7 | 9 | 21 | Lemma 7.8 holds in real reductive Cartan coordinates, with the stated Fréchet hypotheses on the source, its smooth contragredient and the larger representation. The compact derivative bound and common metric model give a continuous linear equivalence agreeing pointwise with the given map. The group data are explicit in Frame, Model and Geometry. Fresh 4891737 / `9a544cb6ac7d40d9a7ce907fd2237cd7` on `72635432b919`, no build or replay hit. All 20 theorem paths on 4891654 were empty. |
| AV58 | bc0d243b1e | 3 | 12 | Weight transport by an inner lift, diagonalization after clearing denominators, and discrete profiles of the supplied twisted kernel and cokernel. Fresh job 4891839, request bd5f8efa06fc4bb5aa5d2bcb24142213, record 4891936. Repeated after the simple root, linkage and finite character dependencies changed on main. These declarations use the actual complexes, without constructing the two series of #69. |
| TY44 | c5ab204653 | 7 | 42 | Counting v4 Definition 4.2, (4.3) and (6.8)–(6.9). For #267 the diagonal eigenvector equations are equivalent for all vectors and orders under coordinate differentiation. A nonzero eigenvector gives a unique integral label, and the whole basis of an integral model gives the predicted Lie weights. For #293 conjugation of irreducible classes on commutative line groups agrees with simultaneous conjugation of scalar triples, including representative independence and the permutation criterion for separated targets. The final checks follow an explicit comparison of the two presentations of the weight functional and disambiguation of the character equivalence in the project namespace. No extra axioms. The derivative hypothesis on the actual complex group and the analytic parameter comparisons remain separate. |
| AV59 | daf56a4030 | 5 | 14 | Reflection in (3.6) for a single supplied root complex. Additivity and the Verma formula agree definitionally with the original specifications in #70 and #71. No simultaneous construction of complexes or external twisting input. Four Kimi proofs from 4891716 passed unchanged here. Trial 4891723 stopped at the import build before checking them. Fresh job 4891941, request 42f91666fae24e42887f321040a11fec. Field audit 4891978 and replay indexing 4892019. |
| DB40 | 05d3e4be | 6 | 18 | A valid graded assignment forces the genuine action of the defining kernel even with multiplicities. The measured orbit version also obtains compact averaging from continuity. Both applications to 10.6 retain real induction, the ordinary bound and their respective cycle hypotheses. Six algebraic translations were checked with Formal Geyser and merged in 9e61486c. Fresh 4891962 / `1f1aebe77dca4fa3ae7b5452a1f7da14` on `6c2b8a2a27c2`, no build or replay hit. All 18 theorem paths on 4891817 were empty. |
| FP10 | f54e356882 | 2 | 4 | Finite compact orbits on arbitrary joint layers and finite generation of their simple factors over the enveloping algebra. No finite-dimensional hypothesis. Admissibility, unrestricted length and block finiteness remain open. |
| AV60 | 9ab35f1798 | 2 | 5 | Evaluation on every central block and surjectivity on its AV cutoff, including singular points. No external assumption. The orbit and spanning proofs from Kimi job 4891343 were used verbatim. The lifting proof removes a superseded finite-character instance. Fresh job 4892032, request 4a80b397763a4b4fb929ad0df381fe0c. Field audit 4892058 and replay indexing 4892092. |
| TY45 | 553bb068f8 | 4 | 20 | Counting v4 §4, p. 28 and (6.8)–(6.9), #258. For a compatible complex Lie isomorphism, the pullback equations for an integrated fibre determine every coefficient differential on the complex group. The enveloping lift of a compatible Lie action integrates. Any finite Cartan eigenbasis, including the empty one, gives the full weight multiset with multiplicities and an analytic witness for each label. The final check uses explicit equality transport at the underlying fibre type after the first generator rewrite failed. No extra axioms. Construction of the isomorphism and compatible coefficient data on the matrix models remains separate. |
| DB41 | f1443ad0 | 9 | 50 | Projection to the genuine summand of a bounded Casselman–Wallach pair preserves finite length, both sides of the pairing and the original exponent. Includes a trivial kernel and zero image. The projection agrees with the Schrödinger vacuum average and fixes the quotient classes of pure tensors for both determinant tests. Six Formal Geyser translations in 67238641. Fresh 4892096 / `9e165a3ef47a4448b28acafca24511b9` on `cb243ca0ded8`, no build or replay hit. All 42 theorem paths on 4891988 were empty. The ordinary integral quotients and #17 remain in 10.6. |
| AV61 | e18c15ca38 | 4 | 8 | Common gallery for an entire integral orbit, including singular points, by strict progress on positive roots. The comparison of simple labels across one wall remains. Five Kimi terms from 4891475 passed unchanged. Trial 4891558 failed building imports. The project check found a misapplied Finset.ssubset_iff in the sixth proof, corrected by GPT. Fresh job 4892113, request 194e892597bd4cbda081fcf3a8d40660. Replay indexing 4892215. |
| FP11 | b1e90ec9f8 | 4 | 7 | Equivalence of irreducible compact admissibility with finite-dimensional image bounds for every finite-dimensional test. Arbitrary compact group representations are allowed. The pair application uses no finite-dimensional assumption on its ambient module. Fresh job 4892118. |
| TY46 | f09925b35d | 4 | 19 | Counting v4 §4, p. 28 and (6.8)–(6.9), #304. Real smoothness of all complex coefficients of a finite-dimensional action is equivalent to existence of a unique real Lie homomorphism giving every coefficient derivative. Pullback along a smooth group map composes with its differential, also in the presence of a kernel. The test algebra is global and the representation space needs no norm. No extra axioms. Complex linearity for a chosen complex Lie structure and identification of the matrix group still require separate arguments. |
| AV62 | a90f53e5bc | 4 | 13 | The Cartan and root recursion, one generator for the inverse string, the initial span in the quotient, and a finite stable envelope on power torsion. Nine unchanged Kimi proofs from 4892049 and 4892123, one sequential Codex handoff from 4892112 and three assembly proofs. Fresh job 4892242, request ffda524f65784f9da6f95c5436905692. Replay indexing 4892284. |
| WC1 | 1b16343bdd | 7 | 12 | Weak order at the wall from regular translation and an integral ray that scales orbit differences, plus composition-list substitution and counting. No assumption of wall evaluation. Fresh job 4892035. The surviving column equality remains open. |
| TY47 | a6b06864ae | 6 | 29 | Counting v4 §4.1 before (4.1), the genuine convention of §6 and JAMS p. 5, #252. Strongly continuous Fréchet actions with weak differential and finite Harish-Chandra length on compact finite vectors are admissible for finite systems. Under the stated compact measure, commutativity and one-parameter hypotheses the inclusion is bijective on simple classes. Both read the same continuous character and invert by its line. The matrix specializations include both unitary sheets, all finite systems and the lifted phase. The direct transport argument works through any continuous homomorphism. No extra axioms. The comparison of families and full paper parameters is separate. |
| TOP4 | c31ba0084a | 155 | 720 | Removed VermaTop and its projection, separated the ordinary profile from the orbit calculation and used the proved top column in tensor and dominant tests. Dependency changes on 805e330d require fresh replay of 155 modules including associated cycles. Job 4891940. Field check 4892087 found no paths from the top column or top coordinate to the four checked classes. The tensor calculation uses classification, the tensor identity and central orbits. Counting 3.19 still uses the block comparisons and projective splitting, among other inputs. |
| TOP5 | 0131bc5702 | 10 | 31 | New dependent centre and twisting results on a90a8c6c after the import split and removal of the top-column input. CPU job 4892194 checks 31 additional declarations including the two reviewed twisting statements. |
| TOP6 | a8e299d910 | 10 | 23 | Additional dependents through 43a2847b, including WC1, the gallery argument and the polynomial model. Fresh CPU job 4892377. Total TOP4 to TOP6 coverage is 774 declarations across 175 modules. |
| DB42 | 42df139d | 13 | 40 | Equivariant projection and section on both full lifts and both radical quotients, preservation of pairings and the two determinant tests, and equivalence of second readings, measurements and outputs. Four Formal Geyser translations in d913bf17. Fresh 4892310 / `77b4665fed294b82b6c3100ca1612b8a` on `45f458419a0a`, no build or replay hit. All 35 theorem paths on 4891988 were empty. The weak section estimate in #17 is independent. |
| FP12 | 234cdf0e05 | 5 | 11 | Admissibility of arbitrary joint layers, recovery of every simple joint layer as a Harish-Chandra pair and finite series under detection of strict invariant intervals. CPU jobs 4892289 and 4892463. General detection and finiteness at a character remain open. |
| RS1 | 93f8289404 | 1 | 6 | Six definitions for the two parameter comparison in S3 of the specialization note. A possibly noncommutative ring acts on the original module. The interchange identity is stated, its proof and the geometric application remain open. CPU job 4892599. |
| DUF6 | 9c0e69c6e0 | 8 | 11 | Primitive annihilators of filtered quotients occur on individual simple layers. For every central character this makes the Verma quotient criterion equivalent to realization by a Weyl translate. Jobs 4892387 and 4892465, with 4892595 replacing the three Verma applications after the TOP4 import changes. The dominant lifting argument and the two ordinary Verma inputs remain open. |
| TY48 | 5823b1e29b | 16 | 69 | Counting v4 Definition 4.2 and 7.1–7.3, #269, #268, #280 and #305. Two velocities on real tests, reindexing on the full matrix weight coset, differentials of regular coefficients and real Lie equations on all four charts. No assertion that all parameters integrate. Jobs 4891607 and 4892131 checked the original targets. After whitespace in RealEquationTests changed, 4892580 replayed that file and its two dependants. The two independent results from RealEquationTerms retain their original evidence. Fresh, 61 theorems and 8 definitions. |
| DB43 | 21ab6885 | 4 | 8 | Filtration support on the projected genuine summand. The mixed weak identity uses its source ranks, the real induction comparison and measured second quotients with the two weak tests where necessary. The marked case constructs the measurements. Fresh 4892621 / `faab661e670f4258b35afa1cc4611e6d` on `7206f1a13ed1`, no build or replay hit. All eight paths on 4892500 were empty. The direct scalar estimate in #17 remains open. |
| JUC1 | 4302d4e4c0 | 6 | 24 | JAMS Theorem 2.1, #339 for #321. A nonzero continuous coefficient in the left regular Hilbert space gives an invariant form on a simple action with compact image. The defining group and both phases are compact for either definite signature. All such original special actions are unitarizable. The import closure uses the deck test without LocalAssumptions or a packet registry. Fresh job 4892676 and ledger 4892753. The indefinite signatures remain open. |
| WC5 | 4e8b48659d | 5 | 8 | Counting v4 Lemma 3.15. Simple wall images have at most one factor given the diagonal, support and positivity tests on the substitutions. The separation argument uses the regular Verma filtration. Realization of the substitutions and detection of zero images remain open. Jobs 4892589 and 4892683, with 4892760 for the files affected by whitespace cleanup. |
| RS2 | 04651e4b67 | 15 | 25 | JAMS 9.5, preparatory S3 comparison. The two saturated reductions have the same additive class for commuting injective operators on a Noetherian module, via the common intersection correction. Identification of the two families and descent to their actual support remain open. Jobs 4892702 and 4892779, the latter rechecking the sixteen targets affected by the update to the multiplication lemma. |
| RS3 | 55568c3a4c | 8 | 16 | JAMS 9.5, S3. Quotienting the first fibre by power torsion makes its operator injective. The second fibre is isomorphic over the operator ring to the saturated reduction of RS2. Jobs 4892838 and 4892871. Descent to the required support and realization of the induction families remain open. |
| WC6 | c33dcf10a5 | 8 | 8 | Counting v4, Lemma 3.15. The Weyl element of a returning weight fixes the singular point. Projected tensor operators preserve genuine classes and on a coherent family retain all translates in the chosen block. Jobs 4892847 and 4892905. The composite on simples and the exact zero cases still need proof. |
| DB44 | e5486efa | 16 | 39 | The C* smaller quotient has an ideal power bound and a strict first rank gap. Exactness constructs the middle filtration and preserves the full marked class. On the marked locus this gives the global support theorem and single weight test on every normalized realization. Four Formal Geyser translations in 858cf7ee. Fresh 4892869 / `491ea9fd5feb4f6bbfe33c6fa6b89c1f` on `f8be056c951a`, no build or replay hit. All 36 theorem paths on 4892500 were empty. The numerical lower estimate in #17 is separate. |
| OA1 | 6445ff9a86 | 8 | 13 | JAMS 9.5, S1. The kernel and cokernel index is additive for composable maps with the six specified modules in the domain of additivity. No splitting assumption. Jobs 4892918 and 4892930. Independence of comparisons and descent to the actual support are still open. |
| JCC1 | 038631c27b | 2 | 10 | JAMS Theorem 2.1, #354 for #322. The zero Cartan coordinate puts the full standard group in its compact subgroup at real rank zero. The original Casselman–Wallach action then has an invariant positive definite form. The exact reduction retains every positive-rank case and both parity ranges. No packet registration or ideal comparison is an input. Fresh job 4892964 and ledger 4893009. |
| OA2 | 12cac51030 | 10 | 20 | JAMS 9.5, S1. Open isomorphisms compose for subquotient-closed classes with extensions inside the ambient class. Both base-change projections and the elementary index values are proved. Job 4893001. The scalar argument, comparison independence and support descent remain open. |
| DB45 | 9a083c0f | 9 | 15 | Arbitrary source multiplicities yield assigned classes on the actual quotients in both steps, with unique second classes, the common section sum and the mixed projection. Four Formal Geyser translations in eac5c415. Open quotient exactness and the sign calculation were proved separately. Fresh 4893051 / `c3d52e0357aa4cb69d0cd7becd2110f8` on `bdd9e8529f3a`, no build or replay hit. All 15 theorem paths on 4892922 were empty. The numerical comparison in #17 and the full stabilizer calculation #356 remain open. |
| OA3 | 9fb2881f26 | 9 | 12 | JAMS 9.5, S1. The two-index comparison is additive under composition of spans, with uniqueness conditional on agreement up to an automorphism off the closed complement. Job 4893083. The fibre argument and the filtration retraction remain open. |
| TY49 | 181e754036 | 17 | 115 | Counting v4 Definition 4.2, (4.3), (6.9) and 7.1–7.3, #294, #295, #306 and #319. Four topological family equivalences, transport of simple classes, coordinate exponentials and the complexification of the real homomorphism. The class conditions and smooth chart hypotheses remain explicit. The setting supplies centrality of the real kernel. Integration of an arbitrary Lie action remains open. Fresh jobs 4892614, 4892401 and 4892382 checked 88 theorems and 27 definitions. Ledger 4892915. After a trailing whitespace change, job 4892989 and ledger 4893121 rechecked the 23 declarations in the affected three modules. The unchanged control declaration retains its original replay. |
| JLC1 | c54a03a54a | 9 | 39 | JAMS (2.1), (2.2) and Theorem 2.1, #340 for #320. The identity generator belongs to the invariant kernel. Differentiating translated coefficients proves triviality of positive scalars in both real forms. Compact averaging proves ranks zero and one on the given actions. The reduction retains higher linear ranks, indefinite unitary signatures and positive-rank classical rows. The production proof uses the tensor quotient for generation to avoid the registered packet imports. Fresh jobs 4892805, 4893079 and 4893106 and ledger 4893156. |
| JDF1 | b7760b35c9 | 12 | 45 | JAMS p. 5 and (2.1)–(2.2), #353 for #313. Finite inner product spaces for commutators and orthogonal lifts of fixed vectors give the greatest proper ideal over every full central character of the three matrix enveloping algebras. No character, algebra or highest-weight module is registered. The stable test on a nonzero space is equivalent to annihilator equality under an explicit equality of kernels. The Verma and invariant center comparisons remain separate, including the even orthogonal outer component. Fresh jobs 4893024 and 4893117 and ledger 4893208. |
| OA4 | e4c5c5882d | 13 | 23 | For a commuting submonoid of denominators, vanishing is stable under subquotients and extensions. Open isomorphisms give isomorphisms on point fibres. Over an algebraically closed field the difference of two such maps after scaling has small image for an elementary target with nonzero fibre and finite-dimensional fibres on both sides. Still needed are the geometric fibre hypotheses, the filtration retraction and the cycle comparison. Fresh job 4893132, source comparison 4893232, ledger 4893234. |
| OA5 | 6dfe17cd7f | 16 | 30 | Over an algebraically closed field a point with a commutative coordinate algebra mapping into the operator ring gives finite fibres on modules finite over that algebra. Nonvanishing at the point gives a nonzero fibre by Nakayama. This gives comparison uniqueness inside a subquotient and product closed ambient class containing zeros. A representative gives an additive value under any split of an elementary object. General filtrations and the geometric cycle identifications remain. Fresh 4893277 and 4893428, snapshot 4893462, ledger 4893463. |
| OA6 | 0350bb36e7 | 10 | 23 | For small and elementary factors, any finite filtration total is invariant under isomorphism, splits at any submodule and is independent of the filtration. An additive natural length detecting small objects gives existence, and every reading on the complement extends. The point version assumes such a length, finite generation over the coordinate algebra and the stated ambient closure. Generic length, finite descent and the comparison of top fibres remain. Fresh job 4893508, source comparison 4893561 and ledger 4893562. |
| JGL1 | 36449e7507 | 7 | 31 | JAMS Theorem 2.1, Table 2.1 and (2.2), #371 for #320. Vanishing on Lie generators implies trivial action along continuous one-parameter subgroups. Division ring elimination and separate normalization of the diagonal realize every operator by a compact subgroup on the same space, including real signs, quaternionic rank n with complex dimension 2n and both rank-zero cases. The differential hypothesis remains explicit. Fresh job 4893448 and ledger 4893596. |
| DB47 | 729ed56f | 7 | 21 | [Second rank formula](../../CombUnipotent/Homogeneous/DoubleRankSecond.lean) on the entire complex stabilizer group for each intermediate space. Padded uniqueness includes zero incidence. The full determinant preserves rank and defines both tests on the two central sectors. [First ranks](../../CombUnipotent/Homogeneous/DoubleRankFirstStatement.lean) are a statement here. The first calculation, signature sum and normalized comparison are open in #356. The proof files are unchanged at `da7cf640`. Fresh 4893400 / `250001f032124d789255c7f9fef1b886` on `fbf8f3cf1cc9`, no build or replay hit. All eight theorem paths on 4893141 were empty. |
| TY50 | 276d80d799 | 9 | 83 | Counting v4 Definition 4.2, (4.3), (4.5) and 7.1–7.3, #318 and #323. Ordered irreducible class parameters are equivalent to scalar parameters on all four matrix charts. The quotients have the exact marking ranges, including signature, parity and the empty cases. Cross action has the indicated tensor factor and descends with the same stabilizers. This is the finite-dimensional matrix comparison. The full analytic identification and coherent continuation remain open. Updates to shared dependencies after job 4892993 required a fresh replay at the integrated revision. Job 4893543 checked 58 theorems, 23 definitions and two structures. Ledger 4893602. |
| OA7 | 7088dc6651 | 11 | 23 | For modules finite over Noetherian coordinates, the radical support bound and separation by a principal open give a finite additive generic length at one minimal prime detecting the chosen orbit. The class retraction now applies without a length postulate. The full support comparison, stabilizer readings and application to Rees modules remain open. Jobs 4893598, 4893622, 4893644 and 4893687, independent file check 4893711 and ledger 4893712. |
| DB49 | 8227ac47 | 10 | 41 | [Joint incidence](../../CombUnipotent/Homogeneous/DoubleRankIncidence.lean) is equivalent to both signed descents. [T4](../../CombUnipotent/Homogeneous/DoubleRankSignatures.lean) gives the induction coefficients, with the two B and D copies, both C and M tests, and both quaternionic restrictions. At size at least two the support and matrix identity hold on the actual orbit sets, including failed incidence and zero padding. This is the signed calculation of #356. The first fibre ranks and assembly of T6 are separate. Files unchanged at `fc7fe5ad`. Fresh 4893651 / `c0bca714398e4d099c56085814419ef9` on `37b207c02ee4`, no build or replay hit. All 37 theorem paths on 4893409 were empty. |
| JUP1 | 5ce109bcaf | 8 | 29 | JAMS Theorem 2.1, Table 2.1 and (2.2), #372 for #321. Real powers of the positive Gram matrix give determinant-one isometries. Their lifts preserve the original phase and realize every operator on the compact subgroup when the differential is zero. Both unitary rows and all dimensions are included. The proof uses the signature form comparison from #360 and the direction argument from #371. The differential condition is explicit. Fresh job 4893526 and ledger 4893768. |
| OA8 | d320e591d5 | 10 | 18 | Over a finite type coordinate algebra over an algebraically closed field, pointwise support gives the radical bound. Equal classes have equal support tests at separated points and descend if both vanish. Finite orbit iteration, stabilizer fibres and the Rees application remain open. Job 4893744, independent file check 4893845 and ledger 4893858. |
| TY51 | 62cfcff5a2 | 8 | 37 | Counting v4 Definition 4.2, (6.8)–(6.9) and 7.1–7.3, #330–#332. Integration along segments proves the real coordinate chain rule for invariant fields. Smooth cutoffs extend local tests, so a smooth local inverse makes the coordinate derivatives separating. Real coordinates of a finite-dimensional operator recover the derived action under the coefficient identities. The existence of the required matrix charts and the full analytic and coherent family comparisons remain open. Fresh job 4893668 checked 36 theorems and one definition. Ledger 4893731. |
| OA9 | 05c7174726 | 13 | 26 | For arbitrary operator rings with conjugation of finite type coordinates over an algebraically closed field, equality of classes of coordinate finite modules on a finite homogeneous cover descends to every closed bound and implies equality of point supports. Pieces with equal ideals may be removed together. The class of the full stabilizer and the application to the two specialized fibres remain open. Job 4893930, independent file check 4893962 and ledger 4893968. |
| JQC1 | 69af950979 | 10 | 42 | JAMS (2.1)–(2.2) and Theorem 2.1, #396 for #320 and #321. Matrix-unit commutators, the Verma left ideal and full-group invariance from #333 give the trace Casimir scalar for every integral doubled list of the right length. This includes singular parameters, matrix size zero and infinite-dimensional actions. Its sign and the invariant subspace criterion are separate. Fresh job 4893897 and ledger 4893971. |
| DB48 | 6fe92e3c | 7 | 20 | [First transfer](../../CombUnipotent/Homogeneous/DoubleRankFirst.lean) for all regular source fibres. At defect zero each quotient has full rank. At defect one the orientation is onto and the two quotient ranks sum to the source rank. Both first maps vanish on the opposite sector. [Two consecutive lifts](../../CombUnipotent/Homogeneous/DoubleRankDouble.lean) give the incident sum at a fixed signature (#356). FormalGeyser 4893638 / 4893652 produced 6 Kimi replies at peak 6, no tool calls, 5 directly verified. GPT supplied the remaining proof. Files unchanged at `7f48609b`. Fresh 4893719 / `00ec4614031946a49c05fc9d5abaf178` on `c5cc6466653c`, no build or replay hit. All 19 theorem paths on 4893409 were empty. |
| DB50 | 7c9a6c55 | 10 | 26 | [T6](../../CombUnipotent/Homogeneous/DoubleRankTotal.lean) on every matching complex class in (4.9), for good descents of size at least two in all six types, with [the separate member tests](../../CombUnipotent/Homogeneous/DoubleRankTests.lean) and termwise vanishing on the opposite sector. [Associated classes](../../CombUnipotent/Homogeneous/DoubleRankAssociated.lean) of valid symbols satisfy the central test even on ideal thickenings. This computes the geometric side of 10.5 and 10.6. The real induction input (9.38) is separate. Files unchanged at `84ae0eaa`. Fresh 4893823 / `6a9ced85dd1c4da69b1225064682873d` on `9a5fc29756ab`, no build or replay hit. All 21 theorem paths on 4893409 were empty. |
| DB51 | 84ae0eaa | 34 | 108 | Rechecked every DB47–DB50 declaration after removal of `jointHowe` from the imported `LocalAssumptions` (2593788e). `Replay.lean pending` on 4893883 selected all 108. Fresh 4893905 / `99aa20b4ee4f4959812685309ed3a881` on `2834a52ac04c`, no build or replay hit. The 85 theorems and 23 definitions retain their type hashes, kinds and axiom lists. The geometric result T6 has no registered inputs. The analytic comparison still requires (9.38). |
| RS4 | 01a626d374 | 5 | 13 | The actual successive reductions, after removing power torsion on each axis, have equal classes in any subquotient-closed class containing the unsaturated fibre and intersection term. No flatness at the origin is assumed. Descent of the operator ring at the origin, top stabilizer readings and the family application remain open. Job 4893996, independent file check 4894025 and ledger 4894028. |
| JNS1 | c53fb1b0de | 5 | 25 | JAMS (2.1)–(2.2), #397 for #321 and #320. The string of size a contributes (a³ − a)/3. On the actual sorted doubled neutral parameter the quadratic bound is strict for two or more positive parts, with equality for the empty list and a single row. #398 compares this with the finite-dimensional weights. Fresh job 4893915 and ledger 4894046. |
| WE1 | 4889a6874e | 10 | 14 | For every shifted Verma parameter, the ordered negative monomials remain independent on each nonzero vector. A nonzero primitive vector gives an injective intertwiner, including the ambient simple case. Primitive vectors for nonsimple positive roots and the complete singular column remain open. Jobs 4893636, 4893688 and 4893767, independent file check 4893837 and ledger 4893862. Replayed the nine affected declarations at 0d68c90b on 4894030 after the registry change. Ledger check 4894055 confirmed identical types and axioms. |
| WC7 | 68ed1b31de | 8 | 8 | Counting v4 Lemma 3.15. Actual tensor operators and the central projection give one positive substitution on every row. Each simple goes to zero or the corresponding singular simple. Jobs 4892965, 4892994 and 4893068. Only the list concatenation proof is retained from the first batch, since the existing orbit span argument covers all singular blocks. The exact set of zero images remains open. Replayed the eight declarations at 0d68c90b on 4894030 after the registry change and the timeout of 4893238. Ledger check 4894055 confirmed identical types and axioms. |
| WC8 | 3e001c25e9 | 13 | 17 | Counting v4 Lemma 3.15. The surviving column in every row follows from positive integral Verma embeddings. The nonsimple root embeddings remain open. Jobs 4893068 and 4894030. Rechecked all affected modules after the timeout of 4893238 and registry changes. Independent source check 4894054 and ledger jobs 4893233 and 4894056. |
| JAR1 | 9158f8b40c | 6 | 24 | JAMS (2.1)–(2.2) and Theorem 2.1, #370 for #320 and #321. The actual full central kernel and the greatest ideal comparison give the augmentation test for the empty partition and single rows. This removes these cases on the original actions, independently of any packet classification. Positive rank classical rows and multirow type A assertions remain. Fresh jobs 4893540 and 4893640, with a joint replay of the two final modules after upstream imports changed. Field check 4894060 found no paths to the 54 registered fields from eight theorem roots, including reduced_multirow. The shared imports still include LocalAssumptions. Ledger 4894073. |
| RS5 | 2a798b95f9 | 7 | 19 | Change of action through the quotient of the operator ring at the origin. Equality of supports and classes on the actual support for a finite homogeneous cover under coordinate finiteness and the common bound. Full stabilizer readings and the specific induction family remain open. Jobs 4894059 and 4894067, independent source check 4894099 and ledger 4894137. |
| RS6 | cc90bbb734 | 9 | 17 | The opposite filtration proves the common correction is finite and supported on the same bound as the ordinary origin. Comparison now assumes the bound only on that origin for the parameter quotient. Stabilizer readings and the application to induction remain open. Jobs 4894067 and 4894160, independent source check 4894204 and ledger 4894219. |
| WE3 | fe7e758cf4 | 7 | 7 | The common kernel on a finite span specializes at zero from an infinite sequence of polynomial tuples. Independent of project inputs. The Verma application at a fixed relative weight remains open. Jobs 4894156 and 4894213, independent source check 4894243 and ledger 4894244. |
| OA10 | 55ec10e741 | 4 | 12 | Closed injectivity and comparison on the actual support within a domain stable under isomorphisms, subquotients and sums and containing zero. No extension closure of that domain is required. Rational specialization and top stabilizer readings remain open. Job 4894242, independent source check 4894280 and ledger 4894294. |
| RS7 | 60cea0057d | 6 | 18 | Proved rationality for the full compact cover is stable and inherited at the origin. Both iterated fibres thus have the same support and class inside the rational domain. The geometric cycle reading remains. Job 4894321, independent source check 4894419 and ledger 4894429. |
| JRA1 | cbad56d1c8 | 9 | 42 | JAMS (2.2), #424 for the two-row real test in #320. The indexed system has value and derivative errors of order exp(−3t/2). The matched equation with nonzero initial value forces a nonzero leading pair for every complex mode, including zero. The group application remains separate. Fresh job 4894371 and ledger 4894442. |
| JFV1 | 9af68de28d | 15 | 54 | JAMS (2.1)–(2.2), #398 for #320 and #321. On a nonzero module with the specified annihilator a finite Lie subspace exists exactly for the empty or single-row partitions. This proves unitarity for all four type A rows under the finite subspace condition. Multirow unitarity remains open. Job 4894126 used the trimmed imports of SpecialPiece for the final replay after a change in its earlier transitive dependencies. Job 4894462 found no paths from the 12 application theorems to the 53 registered fields. Ledger 4894487. |
| WE2 | a7c669c352 | 13 | 20 | Negative simple-string descent gives primitive vectors along infinitely many slices. Specialization to the original parameter remains open. Jobs 4893767, 4893943, 4893950, 4894063, 4894156, independent source check 4894185, ledger 4894199. After retirement of oscillatorModel the ten affected declarations were rechecked on fb45645f by 4894308 and 4894389 with identical types and axioms. |
| WE4 | 543fef91b0 | 8 | 25 | Proved all positive integral Verma embeddings by fixed relative weight polynomial specialization. Standards.wall_column holds for every admissible lattice and all rows. The use of WallNumbers in the paper remains to be removed. Job 4894308, source check 4894363 and ledger 4894388. Moving the pullback definition upstream changed the import closure. On 2ce5c715 all 35 affected WE2 and WE4 targets in 14 modules passed fresh replay 4894444 with unchanged type hashes and axioms (4894521). |
| JRF1 | 4bff2253bb | 7 | 19 | JAMS (2.2), #425 for #320. A periodic one-parameter subgroup acting continuously on the given nonzero Fréchet space admits a vector and continuous dual vector of the same weight with nonzero pairing. The boundary construction in #427 needs additional radial identities. Fresh job 4894448 and ledger 4894541. |
| JRH1 | 4b7f24837d | 7 | 25 | JAMS (2.2), #426 for #320. A simple action with the specified coefficient equations and finite translates is unitarizable given a nonzero continuous L with LH = −L and LF = 0. The form is constructed on the given space. The hypotheses on real GL₂ remain in #427 and #428. Fresh jobs 4894416 and 4894493 and ledger 4894553. |
| DB53 | 0cba7f33 | 12 | 58 | [The actual geometric sum](../../CombUnipotent/Homogeneous/DoubleRankActual.lean) on all good filtrations. Comparison with the bundle class, determinant on every ideal layer, zero rank, and the matching middle vacuum characters. The normalized target still needs (9.38). Fresh 4894258 / `2decf2408c6d48ae9c4b4b2ef8b598ea` on `4758e7fbe7f7`, no build or replay hit. All 49 theorem paths were empty on 4893874, as were the 85 DB51 paths checked there after the change of inputs. Formal Geyser `d230350243d11926d111d978` on 4893932 and 4893942 supplied five verified proofs from six Kimi replies, peak six, no tools or attachment reads. The remaining proof was supplied independently. |
| DB54 | d39d26bc | 9 | 26 | [Comparison on the given flag](../../CombUnipotent/Homogeneous/DoubleRankOnFlag.lean), change of normalized section model, zero section for the full Levi and integral recovery. Support inclusion for the bound and (9.38) for the comparison are independent inputs. Fresh 4894322 / `081e49d2c9304ee1824ce39327bd7ae6` on `9e6ec7544d98`, no build or replay hit. All 24 theorem paths were empty on 4893874. Formal Geyser `c06cfe6db8e7b298192d725b` on 4894074 and 4894234 returned six Kimi replies, peak six, no tools or attachment reads. Five proofs verified directly. The row proof needed a namespace correction. |
| DB54R | d4834b76 | 55 | 192 | #356 in full after #365 removed `oscillatorModel` and related induction inputs changed. Strict coverage reached 11,527 modules. The impact review and the Lean filter on 4894398 selected all 158 theorems and 34 definitions of DB47–DB50 and DB53–DB54. Fresh 4894415 / `ec4ad4e460fa49a39111ea38991e9dc5` on `9df21daf8490` had no build or replay hit. All types, kinds and axiom lists agree with the earlier checks. All 158 theorem paths were empty on 4894537 using the same revision and the checked build delta. The ledger conversion ran on 4894536. This verifies the geometric side and its comparison under (9.38). The induction formula remains open in #17. |
| JRB1 | fcdc2fe0c6 | 11 | 38 | JAMS (2.2), #427 for #320. Derive the radial equations from the weak flows and root identities. Under the stated growth bound the matched mode yields a nonzero continuous lower triangular functional. It kills the lower generator, has diagonal weight minus one and transforms by the integrated character. The group application remains in #428. Fresh jobs 4894595 and 4894653 and ledger 4894785. |
| RS8 | 0a1f0042d1 | 7 | 19 | The integral full-stabilizer cycle reads the common supported class on each partition bound. This step assumes the common class and a bound on one module. Fresh jobs 4894321 and 4894489, paired sources 4894524 and ledger 4894801. |
| RS9 | d9c3201ba1 | 5 | 9 | Under a nilpotent bound at the ordinary origin the two specializations agree on support and each integral mixed top class. Uses a surjective compact cover. Fresh job 4894489, paired sources 4894682 and ledger 4894803. |
| RS10 | b3f60356b7 | 6 | 12 | Projection to each full stabilizer reads all the ideal layers, including the nonreduced contribution. Joint detection applies to the integral mixed class. Fresh job 4894489, paired sources 4894791 and ledger 4894799. |
| DB55B | 9d25bcf2 | 5 | 9 | [The actual section sum](../../CombUnipotent/Homogeneous/DoubleRankSections.lean) and [comparison with the geometric sum](../../CombUnipotent/Homogeneous/DoubleRankSectionSum.lean) on arbitrary assigned sources. (9.38) on the actual normalized sections gives the weak identity, including after projecting a mixed source. The marked case reduces to equality of sums. Fresh 4894502 / `c430a562dc22474998921863d6fd24d7` on `a9ba3803dc57`, no build or replay hit. On the frozen source all nine theorem paths were empty on 4894962. This checks the conditional implication. The lower estimate remains open. |
| JSC1 | 5d1a52fab0 | 10 | 43 | JAMS (2.1)–(2.2), #483 for #321. Triviality of the lifted scalar circle on every special action. Reduction to determinant one and phase one in positive size, and exclusion of genuine special actions on the determinant cover in odd total dimension. The remaining indefinite cases include every even size on the cover and both parities on the ordinary group. Fresh job 4895220. No import of the registered assumptions. Ledger 4895359. |
| JRG1 | 61359c93a4 | 23 | 103 | JAMS (2.1)–(2.2), #428 for #320. Prove the weak flows, the singular Casimir equation, the uniform height bound and generation up to positive scalars and two representatives. The full real group in size two is covered on the original action. Reduce the real multirow case to ranks at least three and keep the quaternionic range. Fresh job 4894888. The singular proof imports no registered assumptions. The single row argument reaches the registration module through earlier imports. Job 4895192 found no paths from the four application theorems to any of the 53 registered fields. Ledger 4895262. After integration of f4de70a1 changed eleven imports of the single row argument, fresh job 4895306 at fbd2b330 rechecked just the four declarations in JAMSRealTwo. Job 4895467 found no paths from its three theorems to any of the 51 fields in that snapshot. Ledger 4895479 selected exactly these four and confirmed identical types and axioms. The other 99 declarations, including the singular case, have unchanged inputs. |
| RS20 | f3aeed93ef | 11 | 23 | For a finite-dimensional space of scaled Lie operators over any field, their commutator relation and centrality of the parameters give the ascending chain condition on finite families. Uses the graded lifting theorem of #355. Admissibility and the family construction remain separate. Fresh worker 4895486, paired sources 4895552, ledger 4895577. |
| JCM1 | a5baddccfc | 11 | 41 | JAMS Table 2.1 and (2.2), #490 for #321. Prove the full determinant one matrix comparison for signature (1,1) and the height of the split diagonal and inverse. The lifted paths and the action remain in #492 and #493. Fresh job 4895663 after correcting the subgroup closure argument that blocked the build in 4895605. No import of the registered assumptions. Ledger 4895704. |
| JMP1 | 4e1f81c980 | 4 | 11 | JAMS (2.2), #517 for #320. Normalize a coefficient at its maximum on a compact set and derive the sign of a scalar sum of weak squares on the original space. No dimension or unitarity hypothesis. The square identity and the compact directions for the quaternionic application remain in #518 and #519. Fresh job 4895732, no import of the registered assumptions. Ledger 4895759. |
| RS10B | 7a2fd6919b | 2 | 3 | One integral cycle realizes both layer sums and homogeneous bundle classes in the common closure. The two-parameter model is still required. Fresh worker 4894839, paired sources 4894938, ledger 4895274. |
| RS11 | 51c5369fbb | 6 | 7 | Finite compact types force local nilpotence of an equivariant operator raising a separated filtration. Uniform powers on a finite space only. Fresh worker 4894839, paired sources 4894942, ledger 4895276. |
| RS12 | 1ab88ea225 | 10 | 11 | Graded origin with finite compact types and finite over the slice has nilpotent support. Rechecked the degree projections after removing the scalar tower hypothesis. Fresh worker 4894839, paired sources 4895056, ledger 4895266. |
| RS13 | ba769b8f9e | 8 | 11 | A Noetherian family gives a finite origin over the slice when the parameters generate the kernel and symbols and compact operators generate the residue algebra. Fresh worker 4894839, paired sources 4895095, ledger 4895275. |
| RS14 | 2af67ef8e0 | 7 | 8 | Algebraic averaging of conjugates for the full cover on locally finite rational spaces. No splitting or multiplicity hypothesis is used. Fresh worker 4894839, paired sources 4895117, ledger 4895272. |
| RS15 | 4ad63c2f29 | 10 | 11 | Average a section over the whole cover to bound compact types on the origin. The family comparison still needs the degree projections, generator and kernel hypotheses. Fresh workers 4894839 and 4895282, paired sources 4895323, ledger 4895338. |
| RS15SYNC | b32e24c014 | 20 | 26 | After integrating #391 and IntegralCycleReflectionTwists, rechecked the 26 affected targets in RS10B through RS15. Fresh worker 4895354, paired sources 4895348 and ledger 4895741. |
| RS16 | e60800de8c | 13 | 21 | Use the common annihilator of the ordinary origin and intersection correction. A compact lowering operator need only factor on the family, and vanishes on both terms. The comparison on these terms retains supported classes and homogeneous realizations without a generation condition on the kernel. First four targets checked on 4895282. Fresh worker 4895354, paired sources 4895641, ledger 4895742. |
| RS17 | b03b3c9806 | 7 | 10 | Construct the equivariant coordinate algebra action from the scaled commutator, compact lowering and cover covariance, and prove generation of the joint quotient. Fresh worker 4895354, paired sources 4895694, ledger 4895737. |
| RS18 | 53b980919c | 6 | 8 | Descend the finite reconstruction and all degree-one shifts to obtain separation on the ordinary origin independently of flatness. Fresh worker 4895620, paired sources 4895667, ledger 4895766. |
| RS19 | bb22bc2d00 | 8 | 14 | Regularity of each axis, rationality and finite compact multiplicities over both parameters follow from an admissible polynomial embedding. Fresh workers 4895620 and 4895740, paired sources 4895758 and ledger 4895774. |
| RS17SYNC | deb6ebfc53 | 8 | 10 | The import refactoring for oscillator directions and the quaternionic line affected ten declarations in RS10B–RS17. Fresh worker 4895765, paired sources 4895762 and ledger 4895823. |
| JCL1 | 28b7c14b7b | 5 | 38 | JAMS Table 2.1 and (2.2), #492 for #321. Lift the generated subgroup with phase one, recover the four real paths and compare all operators on the given space. The split criterion still needs the transported differential in #493. Fresh job 4895804 after resolving the cast at the identity. No import of the registered assumptions. Ledger 4895853. |
| JSQ1 | a2c367c5f3 | 9 | 36 | JAMS (2.1)–(2.2), #518 for #320. Contract all shifted minor equations, prove the scalar identity under those relations and verify the strict sign for positive quaternionic rank. The actual minor relations and compact paths remain separate. Fresh job 4895843, with the last three targets checked after resolving the length of the parameter list. No import of the registered assumptions. Ledger 4895911. |
| RS23 | b232d5c1aa | 7 | 9 | Subtract the fibre of any stable submodule using the opposite filtrations of S2. This gives the saturated quotient without a flatness hypothesis. Nested lattices agree in the universal class and torsion-free quotients give additivity. Fresh worker 4895859, paired sources 4895912, ledger 4895926. |
| RS24 | cf649c84f2 | 9 | 10 | For any two Noetherian lattices of equal saturation, a uniform shift identifies their special classes. Specialization is additive for an intertwined short exact sequence with Noetherian middle term and injective parameters on the middle and last terms, on the indicated subquotient-closed domain. Fresh worker 4895931, paired sources 4895957, ledger 4895973. |
| RS21 | c1a4408206 | 2 | 2 | For a finite graded operator family with classical cover, prove the two supported class equalities, detected support, and the same integral realizations on every allowed closure. Derive the compact conditions from the polynomial embedding. Fresh worker 4895851, paired sources 4895874, ledger 4895952. |
| RS22 | 647e725c01 | 8 | 11 | Admissible families in an arbitrary ambient operator algebra. Pass to the generated action retaining all cover elements and transporting the Lie-part generators and the grading. The actual compact enlargement is tracked in #524. Fresh worker 4895851, paired sources 4895928, ledger 4895953. |
| RS22SYNC | 1699eae5c2 | 3 | 3 | After integrating the parabolic, section and distribution import changes, rechecked the three affected comparisons in RS21–RS22. Fresh worker 4895968, paired sources 4895967 and ledger 4896038. |
| RS25 | f774a3a23e | 6 | 8 | S4 recovers finite levels and eventual recurrence from a finite polynomial symbol module with the HC directions, exhaustive layers and compact stability. Identification of the specified axis remains open. Fresh worker 4895994, paired sources 4896019, ledger 4896044. |
| RS26 | b3dce37757 | 4 | 5 | S2 support at a regular central parameter, including density off the divisor over an algebraically closed field. Does not yet identify the two prescribed axes. Fresh worker 4895994, paired sources 4896035, ledger 4896043. |
| JQH1 | d55368d5d8 | 9 | 47 | JAMS Table 2.1 and (2.2), #519 for #320. In the two complex blocks recover skew adjoints over the quaternions, prove compactness in the actual group and verify the exponential velocities of both families. Fresh jobs 4895956 and 4896070 after fixing the lower block comparison and supplying continuity of the matrix adjoint in 4896014. No import of the registered assumptions. Ledger 4896100. |
| GJQH1 | 1f147da7bfd7 | 3 | 9 | The simultaneous coefficient maximum, compact square sum on the actual differential, nonexistence for m > 0 and exact reduction of the residual linear problem. Fresh job 4901968, request 2df2a7b9a60e49ef99ec402c270e4ff5. |
| GJUO1 | 1f147da7bfd7 | 3 | 9 | The two periodic weak flows and the skew pair on one finite piece, the minor product and the ordinary exclusion in all signatures of size at least three with its exact residual equivalence. Fresh job 4901974, request 5016b7464b51475cb039ecd9f46f29fb. |
| WZ1 | a4e1ee2d | 273 | 1121 | Removed WallNumbers and its projection throughout the downstream closure. The first build exposed a missing CentreSpecialization import, fixed before replay. The wall and inverse-basis formulas use proved centre and highest-character instances. Field paths on 4894530 still find translation in singular_AV and comparison and decomposition in lemma_3_19. Fresh job 4894461, paired sources 4894535 and ledger 4894729. |
| WZ2 | a4e1ee2d | 1 | 2 | One dominant regular simple value determines the values at every dominant parameter, including repeated wall rows, simultaneously for a basis. The descent test uses 3.13(iii). Its comparison with the polynomial definition is separate. Fresh job 4894461, paired sources 4894654 and ledger 4894734. |
| WZ3 | 5c13c2cb | 20 | 69 | Twenty additional Howe dependents of Multiplicities were merged during WZ1. Fresh job 4894684, paired sources 4894679 and ledger 4894961. The later QuotientLoss dependency change is reviewed in WZ4. |
| WZ4 | 71291cfb | 55 | 169 | After integrating the revised QuotientLoss and NativeSymbols, repeat the affected 21 targets in eight modules, include the two new declarations there and add all 47 new transitive dependents. This extends WZ1–WZ3 and preserves the existing statement checks. Fresh job 4894926, paired sources 4894924 and ledger 4895345. |
| WZ5 | 7c36deee | 3 | 10 | Three additional dependent modules for the compact cycle comparison entered during WZ4. Reviewed the new applications without replaying unaffected targets. Fresh job 4894926, paired sources 4895020 and ledger 4895343. |
| WZ6 | 363f1b66 | 344 | 1350 | The removal of howePairs, howeBilinear and howeClosure in #391 changed the imports of all 344 modules reviewed in WZ1–WZ5. Rechecked the 1350 distinct declarations once, retaining 11 statement checks. Fresh job 4895339, paired sources 4895332 and ledger 4895764. |
| WZ7 | 6bc876a8 | 43 | 159 | New transitive dependents in real Howe through CenterApplication and JAMSRealTwo. Fresh job 4895532, paired sources 4895527 and ledger 4895771. |
| WZ8 | b4eeea8e | 387 | 1509 | After upstream moved the quaternionic line and oscillator tangent definitions and revised parabolic, chart and distribution dependencies, rechecked the same 1509 declarations including 11 specifications. The first build on 4895783 failed before replay. Fresh job 4895878, paired sources 4895779 with unchanged owners, ledger 4896149. |
| RS28 | 44a893d899 | 8 | 13 | S4 constructs the compact-stable layers and their good filtration from the specified Laurent coefficient spaces. Rechecked after dropping a dimension assumption on the raising lemma and simplifying its dependencies. Fresh worker 4896079, paired sources 4896168, ledger 4896217. |
| RS29 | ad7aaf50a4 | 6 | 6 | S4 identifies the Laurent image with the delayed Rees space and proves a uniform cutoff from finite generation. The image comparison was replayed with the generalized raising lemma. Fresh worker 4896079, paired sources 4896169, ledger 4896216. |
| RS30 | ef035943b6 | 4 | 10 | S4 quotient kernel and intertwining at each representative for a coefficient map onto the delayed Rees space. Identification with the algebraic saturated fibre remains. Fresh worker 4896079, paired sources 4896190, ledger 4896218. |
| JOP1 | 0d4b0c75fe | 4 | 11 | JAMS (2.2), #557 for #321. For arbitrary weak flows with full return at two pi, exclude the two half weights and rule out the shifted product on a common nonzero finite subspace. Stability under B is unnecessary. No application to genuine lifts without the return hypothesis. Fresh job 4896200. No imports of registered assumptions. Ledger 4896221. |
| WZ9 | 41e49fbc | 5 | 15 | Checked all 15 declarations in five further downstream modules on classical and signature character kernels added while WZ8 was running. Fresh worker 4896161, paired sources 4896159 and ledger 4896266. |
| JKF1 | 59e23e89ce | 4 | 10 | JAMS Table 2.1 and (2.2), #556 for #321. Obtain a nonzero compact finite vector by detection, take its orbit span and differentiate there by separation. The compact group is second countable and only its orbit maps need to be continuous. No admissibility hypothesis and no registered inputs. Fresh job 4896279. Ledger 4896302. |
| JUO1 | d494e9b1b3 | 6 | 18 | JAMS Table 2.1 and (2.2), #493 for #321. Transport the differential and the special ideal and apply the split criterion on the original space for [1,1]. Add the single row to remove signature (1,1) on both groups in Theorem 2.1. Fresh jobs 4895959 and 4896004. The singular argument imports no registered assumptions. The last module imports the registration module through the single row argument. Job 4896104 found no paths from the four application theorems to any of 51 registered fields. Ledger 4896147. Three transitive imports of JAMSUnitaryOneOne changed during integration. Fresh job 4896181 at 6f46de17 rechecked its four declarations. Job 4896311 found no paths from its three theorems to the 51 fields. Ledger 4896325 selected precisely these four targets and matched all four types and axiom lists. The other 14 declarations including the singular case have unchanged inputs. |
| JKC1 | 14a647bd36 | 5 | 18 | JAMS (2.2), #558 for #321. Construct both ordinary coordinate circles and the two compact root directions on the actual group. Check the reindexed derivatives and the full period. The genuine phase is excluded. Fresh job 4896281 after fixing the scalar instance in the coordinate derivative. No imports of registered assumptions. Ledger 4896355. |
| RS31 | c0652ac39a | 6 | 7 | Power clearing identifies the saturated kernel and the kernel of specialization on representatives. Coordinate comparison extends to polynomials. Formal Geyser 4896188 and 4896205 supplied three drafts, with an explicit motive for induction and a separate proof of the iterated shift. Clearing remains a hypothesis here. Fresh worker 4896239, paired sources 4896298, ledger 4896314. |
| RS32 | 48a3c44057 | 3 | 4 | Read the finite symbol as a polynomial module with compact action and recover a good filtration. Assumes representative lifts for the coordinates and compact elements and the shifted-image kernel. Fresh worker 4896239, paired sources 4896299, ledger 4896316. |
| RS27 | 6eaa699569 | 10 | 15 | Restrict scaled Lie, compact and parameter operators to a stable graded coefficient lattice. Transfer finite generation and compact lowering, then compare support and integral classes on every containing shape. The ambient covariance, scaled identities, grading, compact lowering and embedding hypotheses remain. Fresh worker 4896067, paired sources 4896341, ledger 4896367. |
| JDC1 | 0b2f59ce21 | 5 | 5 | Finite paired-row criterion over any characteristic-zero field. Formal Geyser 4896382 and 4896408, four replies with peak four, corrected a coordinate reduction and a kernel inclusion before replay. The integral root and multiplicity arguments remain. Fresh worker 4896415, paired sources 4896449, ledger 4896461. |
| DB56 | 23ecadfb | 15 | 73 | [Compact realization in C3](../../CombUnipotent/LeviExtension/CompactModelRealization.lean) under the smooth section realization and full overlap hypotheses, tensor expansion over arbitrary coefficient modules and evaluation at one. Fresh 4894811 / `e8d8e9f01bf64e91aea7ba6df0ab7afb` on `e8e0dbd69cee`, no build or replay hit. All 52 theorem paths were empty on 4894474. Formal Geyser `b4e280fb9a52fede74d5edf0` on 4894484 and 4894519 returned six Kimi replies with peak six and no tool calls or attachment reads. Five proofs verified directly. The proof of triviality of the positive character needed a type annotation and a corrected order lemma. The initial verification on 4894498 lacked a registered build seed. |
| DB57A | 46e13a52 | 23 | 100 | [Admissibility](../../CombUnipotent/LeviExtension/CompactModelChartAdmissible.lean) on the original charts of 7.5, both for descent rows and for split blocks. This proves the compact covariance, detection and finite sampling assertions before surjectivity or computation of the symbol. The registry change in #391 affected all 73 DB56 entries. The pending check 4895316 selected them and 27 new declarations. Fresh 4895329 / `1dd529d69f7942d8bfd5e941ee6f23e8` on `3c356f74aa2b`, no build or replay hit. All 77 theorem paths were empty on 4895801. Kimi returned six replies per Formal Geyser run, peak six and no tools or attachment reads. Five proofs in `ab928e02447f114a830f437e` (4894672, 4894678) and all six in `5044b10af8f50bb1d4d89092` (4894843, 4894869) verified directly. The continuity step was completed separately. |
| DB46 | 0edac433 | 5 | 9 | A graded surjection bounds each fibre rank of the genuine summand by the original reading. A zero reading forces the full effective stabilizer class to vanish. Both lift equations and every separate second quotient hold at zero, including mixed signs, without real induction. The marked case with zero induction prediction is also proved. Fresh 4893147 / `f116c6517871433cad2bc5822603f1c3` on `a6c24d7f0b32`, no build or replay hit. All nine theorem paths on 4893087 were empty. Nonzero predictions still need the lower comparison. |
| DB46P | ffa08e6d | 465 | 1549 | After the shared theory and registered inputs changed, the impact review and `Replay.lean pending` on 4893275 selected 1549 earlier declarations in the doubling chain in addition to the nine DB46 targets. Fresh 4893426 / `259b1118d9564d2f80feed02114980e7` on `5f47467d1cce`. No build or replay hit, no change in types, kinds, projections or axiom lists. The 1231 theorems, 281 ordinary definitions, 35 inductives and 2 named instance projections of `SmoothPair` were inspected separately. This recheck preserves the previously stated conditional scopes. |
| DB46R | ffa08e6d | 5 | 9 | The same change to shared inputs as DB46P reached all five DB46 modules. After 4893404 timed out before a verdict, 4893825 resumed `66323ea271f14a9985f0bac499af611d` on `daeeaa90d4ad`. Fresh pass with neither a build nor a replay hit. The nine theorem signatures and axiom lists agree with DB46. Field inspection 4893570 at 729ed56f covered these 1240 theorems and the eight DB47 theorems. The 1221 empty paths include `lemma_7_9_all`, `theorem_7_12_all`, `lemma_10_6_weak`, `lemma_10_6_empty` and `lemma_10_6_zero`. Sixteen earlier conditional proofs reach `characterIndependent` alone. Eleven older criteria also traverse the record update, whose projections overestimate input use. |
| DB52H | 3f076538 | 470 | 1557 | Shared changes in #351, #374 and #365 required a new review of the DB46P and DB46R declarations. HWJ1 already covered the relocated open quotient theorem. The dependency filter on 4894343 retained 1557 targets. Fresh 4894397 / `ac95ade71b874c7cb630f0d872d85d2a` on `bb90171a320f`, no build or replay hit. The 1239 theorems, 281 definitions, 35 inductives and two named instance projections agree with the previous records in type, kind, projection and axioms. Field inspection on 4895154 found 1212 empty paths, 16 legacy deductions using `characterIndependent` alone and 11 record updates traversing 52 fields each. The paths from `lemma_7_9_all`, `theorem_7_12_all`, `lemma_10_6_weak`, `lemma_10_6_empty` and `lemma_10_6_zero` were empty. The last three retain their explicit hypotheses. |
| DB59B | 1313038d | 38 | 106 | [Surjectivity on each type](../../CombUnipotent/LeviExtension/CompactModelImageEquality.lean), [normalized section comparison](../../CombUnipotent/LeviExtension/CompactModelRowComparison.lean) and [the original Rallis rows](../../CombUnipotent/LeviExtension/CompactModelRows.lean) for #335, #17 and #3. The real compact action is identified on the actual charts, including the diagonal twist. The associated cycle is not computed here. DB58 and DB59 were development checks of the two parts. Fresh 4895850 / `1a948169ba1a46c89d000df2b7ca5ee6` on `5f144355123e`, no build or replay hit. The 83 theorems have empty field paths on 4896008. Kimi returned six replies per Formal Geyser run, peak six and no tools or attachment reads. Directly verified proofs by run were 5 in `19ecd16827515a669a0170e3` (4894929, 4894948), 5 in `1468ce1b753209e0e3e83826` (4894964, 4894970), 6 in `e3914215365aa34940848979` (4895027, 4895052) and 5 in `cc105383172dc917763b1d08` (4895355, 4895360). The properness, jet and twist steps were completed separately. |
| DB52I | 8811837f | 528 | 1740 | The removal of the Howe registry in #391 changed dependencies of DB52H, DB54R and DB55B. The pending check 4895315 retained 1740 targets after allowing for four relocations already checked in HWK1 and fourteen entries in HWK3. Worker 4895334 exhausted system file handles during the build, giving no replay evidence. Fresh retry on another node, 4895847 / `8a0b035625964e5dabfa63e548d2e397` on `203a017458e4`, no build or replay hit. The 1393 theorems, 310 other definitions, 35 inductives and two named instance projections match their prior type, kind, projection and axiom records. Field audit 4896118 found 1369 empty theorem paths, 14 using `characterIndependent` alone and 10 record constructions traversing 50 fields each, including the then existing `rallis` field. Paths are empty for `lemma_7_9_all`, `theorem_7_12_all`, `lemma_10_6_weak`, `lemma_10_6_zero` and `lemma_10_6_empty`. The nonzero cycle prediction in 10.6 remains conditional. |
| DB60C | 31d17164 | 394 | 1279 | After merging DB52I, DB57A and DB59B with the changes to quaternionic and tangent-space dependencies through `70d3c872`, `Replay.lean pending` on 4896128 selected 1207, 10 and 62 declarations respectively. Fresh replay 4896183 / `7f15a4344f9f4fdd9fc0f0cdc31ddb42` on `65df26a2abac` had no build or replay hit. All 1011 theorems, 238 other definitions, two named `SmoothPair` instance projections and 28 inductives matched the statements and standard axioms. On 4896434 the theorem field paths were empty for 987 targets including `lemma_7_9_all`, `theorem_7_12_all`, `lemma_10_6_weak`, `lemma_10_6_zero`, `lemma_10_6_empty`, `compact_doubling` and `compact_7_12`. Fourteen paths use `characterIndependent` alone and ten record constructions traverse the 50 fields then present. The compact restriction is unconditional on cycle formulas. The two nonzero cycle readings in 10.6 still need the lower estimate in #17. |
| RS33 | f62b64ce37 | 7 | 9 | Realize the symbol on the actual iterated quotient with the given descended coordinates and compact operators. The Laurent map must be graded, bounded, exhaustive, have finite sums and allow power clearing. Projection worker 4896322. Fresh worker 4896395, paired sources 4896474, ledger 4896487. |
| JBC1 | 64b28c3569 | 4 | 13 | JAMS (2.2), #590 for #321. The two block polynomials in any unital complex algebra satisfying the shifted minors, including empty blocks. The opposite product uses disjoint blocks with opposite traces. The differential and weight gap remain in #516 and #595. Fresh job 4896571. No import of registered assumptions. Ledger 4896627. |
| JMI1 | 9f221ad142 | 14 | 76 | JAMS (2.1)–(2.2), #515 for #320 and #321. Formal monomials and the half-shifted linear action. The nonzero cyclic vector satisfies the Verma relations for the singleton followed by the long row. Its proper annihilator contains every shifted minor. Transfer remains in #516. Fresh jobs 4895796, 4895932 and 4896015. Six upstream changes led to an initial repeat of the last four declarations. After a second upstream change the final four were checked with the cyclic annihilator defined directly to remove the dependency on the registered assumptions. The other 72 declarations retain their original evidence. Ledger 4896686. |
| GJMK1 | a1c31a63f133 | 5 | 48 | The permutation with all multiplicities, kernel of the full center, cyclic annihilator and all shifted minor equations on the original action. Fresh job 4900514, request c4aa3294f25d4f4f9aa1c0b65f07d137. |
| JCW1 | 1353c280eb | 4 | 9 | JAMS (2.2), #591 for #321. For a jointly continuous compact action, average a nonzero continuous dual weight of a commuting operator. Prove the compact skew equations by weak differentiation. The form need only be semidefinite. The full group assertion remains open. Fresh job 4896707. No imports of registered assumptions. Ledger 4896727. |
| JBP1 | de2a5c2a8d | 5 | 22 | JAMS (2.2), #592 for #321. Lift the first block at double speed with the actual determinant phase. The trace commutes with the full compact part and has a half-integral dual weight in every signature. The extremal form is obtained in #598 using #595. Fresh job 4896653. No imports of registered assumptions. Ledger 4896758. |
| JDC2 | 31cad09765 | 14 | 24 | Counting v4 3.13(ii) iff (iii) and 3.15 with coherent signs, for all allowed lattices and every coset, including a missing wall. Construct the full-lattice test point, prove its exact stabilizer and compare all surviving columns. The polynomial criterion (i) is separate. Rechecked the early wall lemmas because the imported LocalAssumptions changed. Fresh worker 4896756, paired sources 4896883, ledger 4896907. |
| JWG1 | cbbe4c99cf | 12 | 36 | JAMS (2.2), #595 for #321. For two disjoint blocks of total size at least three with opposite traces, prove the gap from compact adjoints, positivity and shifted minors. Continuous matrix entries with the usual brackets allow descent to a nonzero endpoint functional in one of the two orientations. Issue #598 supplies the special action inputs. Fresh job 4896880. No import of registered assumptions. Ledger 4896928. |
| GJEF1 | e7b1bfda2db5 | 7 | 40 | Weak continuity and compact adjoints, the actual dual modes, descent in both orders and the initial form on the given determinant cover in total size at least three. Fresh job 4902683, request 7a0d100da75e4b1a9f8fe6318a6b13c1. |
| GJSF1 | 5f2e7914ab7f | 9 | 77 | The block weights, positive factors, compact cancellations, ordered commutator and recursion of the cross adjoint from the initial form, including the first step. Fresh job 4901631, request 54d5c698ee1246a99d93426857cb7ca7. |
| GJED1 | 8cf60c60f25a | 11 | 94 | Conjugation of matrix entries, the block trace estimate and rapid decay of compact orbit integrals from one polynomial bound. Both orders and the uniform majorants are included. Fresh job 4903317, request 5d23fa541f844ea9b933401aadbce04e. |
| GJES1 | 38f72c3138d7 | 24 | 133 | The continuous mixed series, cancellation of the finite derivatives, uniform boundary limit, invariance and positive definiteness on the original space. Fresh job 4904266, request 85e60cc35b6d4f50851a10329d208a20. |
| GJET1 | d5b63e3b2b2f | 12 | 48 | Measured mixed directions, the common moment bound, both orders of the genuine extremal form, the minimal family at every signature and the exact remaining assertion. Fresh job 4904835, request 1dc9f25668d046a7a06b8270fd7bdc5e. |
| GCUJ1 | 21335b284c31 | 18 | 187 | Finite graded coefficients, signed sums, integral exponents, paired bad heights, generator reversal and both signature tests. Fresh job 4905643, request bcc1c098a22b40c19ba178af2727f572. |
| RS34 | f1a005d77a | 7 | 7 | Recover the good filtration from graded Laurent localization and finite generation over the Lie and parameter algebra. Establish finite support and the homogeneous image from polynomial projections. Formal Geyser 4896440 and 4896467 produced four replies with peak four. The generated-algebra induction needed its explicit motive. The identification on the punctured axis remains a hypothesis. Fresh worker 4896510, paired sources 4896572, ledger 4896631. |
| RS34V | fe8c971c39 | 2 | 2 | The removal of smoothFinite changed LocalAssumptions among transitive dependencies. Rechecked the two affected Laurent criteria. Fresh worker 4896685, paired sources 4896747, ledger 4896921. |
| RS35 | db0c3d9845 | 4 | 4 | Both covering groups and all good filtrations. Convert the common class on the actual support into the original and target bundle cycles. The Laurent module and first lattice are provided separately. Fresh review of the valuation lemmas after the imported smooth registry changed. Fresh worker 4896685, paired sources 4896779, ledger 4896920. |
| RS36 | a9aa834785 | 2 | 2 | Identify the prescribed Laurent axis of an admissible operator family and its two top classes on every containing partition closure. The normalized induction and remaining punctured geometry still require their own identifications. Fresh worker 4896685, paired sources 4896888, ledger 4896922. |
| RS37 | 8df424279a | 8 | 20 | Single-axis reduction and faithful operators. Identify the special locus via the closed limit after an operator change. The application to the actual coordinate map remains. Formal Geyser 908199644617837e8a1f0877 returned four drafts at peak four. Two passed directly and two were repaired before replay. Fresh worker 4896865, paired sources 4896881, ledger 4896902. |
| RS40 | 9d8fa667d2 | 3 | 13 | The regular scalar on the faithful torsion-free first fibre and its specialization maps, with finite generation over a coordinate algebra representing the scaled generators. Fresh worker 4897013, paired sources 4897030, ledger 4897151. |
| RS41 | 7486811ca5 | 5 | 6 | The closed zero slice of the punctured first support is exactly the iterated support at every character. The proof constructs the commuting slice and scalar operators from scaled brackets, compact lowering and finite generation. Fresh worker 4897013, paired sources 4897150, ledger 4897153. |
| JHD1 | f667e88604 | 8 | 21 | JAMS (2.2), #622 for #321. The weak flow derivative of a continuous positive semidefinite form and the left derivative estimate for each positive cutoff. No global integrability of the coefficient is required. Issue #623 supplies the signed group weight. The resulting polynomial bound is treated in #624. Fresh jobs 4897110, 4897178 and 4897231. No import of registered assumptions. Ledger 4897258. |
| GJDW1 | 5341af263217 | 8 | 68 | Properness from the two-sided action on matrices and compact phase, domination of the height and an integrable inverse power with a relative estimate uniform on each finite set of signed lines. Fresh job 4902282, request 5e218221b881405d8f24bcd60fb067d4. |
| GJEB1 | d3780e34cab9 | 15 | 117 | Absorption of the two weak derivatives, the reversed block product, removal of the cutoff, polynomial iteration and the initial moment under moderate growth. Fresh job 4903293, request 5e8d835e273f44d9b1be908be9dfe895. |
| JDP1 | 2697dc70fd | 6 | 8 | The independent first degree and forward sign on all normalized moments, with cancellation of any nonzero left factor. Only the Factors interface retains VermaNumbers here. Formal Geyser jobs 4897005 and 4897026 received four replies at peak four. Three terms passed and one was repaired. Fresh worker 4897069, paired sources 4897107, ledger 4897155. |
| JDP1A | 25fdf5b147 | 1 | 3 | Remove the VermaNumbers argument from factor_sign_iff. Replay its new statement and both other declarations in the same module because the import now uses the independent degree. The reverse implication and existence are separate. Fresh worker 4897235, paired sources 4897256, ledger 4897282. |
| RS43 | fbccc55364 | 2 | 4 | Transfer annihilator powers between good filtrations and compare each support with the torsion-free Laurent reduction. The application requires the stated localized module identification and finiteness. Fresh worker 4897168, paired sources 4897194, ledger 4897221. |
| RS44 | 24f28a46a9 | 1 | 1 | The class comparison on cone and support, concrete punctured support criterion and both stabilizer conventions for every good filtration, assuming the finite embedded family and Laurent identification. The normalized model is separate. Fresh worker 4897253, paired sources 4897273, ledger 4897293. |
| RS45 | 4c45b9bd32 | 89 | 125 | [S5–S6](ac/specialization.md#s5-the-weak-reading-on-the-two-axes) add three definitions and seventeen theorems. The full stabilizer classes on the two reductions determine the same sum of layer ranks. The affine comparison uses the same lattice. Its transfer to a genuine continuous model requires the specified differential and injection. Refresh 105 prior declarations whose imported sources changed. XMU 4909736, request `07ec8200a14a48dba525e5277ee5299f`, checked 106 theorems and 19 definitions with no replay hits or source changes and only the three standard axioms. Receipt 4909832. |
| ACRK1 | 7f778257ac | 12 | 12 | [CR1–CR4](ac/central-ranks.md) prove the image rank comparison and finite-sum additivity without genuineness for [#794](https://github.com/jiajunma/unipotentrepn/issues/794). Fresh replay 4910222, request `59306a9a5d7a492d9788694e2f891e2d`. |
| M830C | 9da5f5ddc6 | 702 | 4851 | Matrix and flag proofs, scoped hypotheses and direct callers. Fresh worker 4926983, record check 4927664. |
| M830U | 9da5f5ddc6 | 4494 | 20504 | Downstream declarations after changing the hypothesis domains and the imports. Fresh worker 4926989, record check 4928055. |
| M438A | 98e3124a5f | 1903 | 11224 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928031, record check 4928330. |
| M438B | 98e3124a5f | 1905 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928045, record check 4928390. |
| M438C | 98e3124a5f | 1905 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928056, record check 4928390. |
| M438D | 98e3124a5f | 1905 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928165, record check 4928879. |
| M438E | 98e3124a5f | 1905 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928182, record check 4928879. |
| M438F | 98e3124a5f | 1905 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928083, record check 4928423. |
| M438G | 98e3124a5f | 1906 | 11175 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928098, record check 4928423. |
| M438H | 98e3124a5f | 1905 | 11174 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4928105, record check 4928516. |
| K841A | 55ccd27695 | 108 | 131 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930157, record check 4930267. |
| K841B | 55ccd27695 | 102 | 102 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930159, record check 4930267. |
| K841C | 55ccd27695 | 101 | 101 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930165, record check 4930267. |
| K841D | 55ccd27695 | 64 | 64 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930166, record check 4930267. |
| K842A | b5ac790100 | 38 | 39 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930660, record check 4930698. |
| K842B | b5ac790100 | 31 | 35 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930666, record check 4930698. |
| K842C | b5ac790100 | 58 | 58 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930669, record check 4930698. |
| K842D | b5ac790100 | 53 | 53 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930670, record check 4930698. |
| K843A | b8371c7c7b | 41 | 50 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930918, record check 4930978. |
| K843B | b8371c7c7b | 32 | 32 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930925, record check 4930978. |
| K843C | b8371c7c7b | 37 | 37 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930926, record check 4930978. |
| K843D | b8371c7c7b | 43 | 48 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4930927, record check 4930978. |
| K844A | 43c01179c7 | 50 | 64 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931207, record check 4931255. |
| K844B | 43c01179c7 | 24 | 24 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931208, record check 4931255. |
| K844C | 43c01179c7 | 24 | 24 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931212, record check 4931255. |
| K844D | 43c01179c7 | 22 | 22 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931217, record check 4931255. |
| K845A | c89b0079a7 | 31 | 36 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931384, record check 4931419. |
| K845B | c89b0079a7 | 48 | 48 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931387, record check 4931419. |
| K845C | c89b0079a7 | 49 | 51 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931390, record check 4931419. |
| K845D | c89b0079a7 | 49 | 51 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931395, record check 4931419. |
| K846A | f3d929c749 | 50 | 55 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931651, record check 4931692. |
| K846B | f3d929c749 | 27 | 28 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931647, record check 4931692. |
| K846C | f3d929c749 | 38 | 42 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931648, record check 4931692. |
| K846D | f3d929c749 | 32 | 36 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4931649, record check 4931692. |
| K847A | 0c81861abb | 62 | 62 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4933111, record check 4934246. |
| K847B | 0c81861abb | 45 | 46 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4933134, record check 4934246. |
| K847C | 0c81861abb | 78 | 97 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4933932, record check 4934246. |
| K847D | 0c81861abb | 106 | 131 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4934200, record check 4934246. |
| BR1A | e5b963d97b | 22 | 71 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4932084, record check 4932134. |
| BR1B | ce93b5ddcd | 292 | 848 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4932361, record check 4932394. |

For the [code-only statements](https://github.com/jiajunma/unipotentrepn/issues/845),
BR1B checks another 848 theorem terms outside Reader, including 845 private
declarations and three local instance proofs. Job 4932353 identified the
pending terms. Job 4932354 froze their inputs. Fresh replay checked the
exact internal names against their owning modules with no differences
from the live Lean sources and only the permitted axioms. The local
instances are checked as proof terms. Neither they nor the private names
become global registrations. Replay checks the Lean terms. The English
statements have their own review and do not supply written proofs.


For the SHEAF join in [#822](https://github.com/jiajunma/unipotentrepn/issues/822),
BR1A covers the 71 Reader names missing from the current replay identities.
These include the question-mark names in the combinatorial algorithms
and four constructors. The isolated lean4hpc client accepted a question
mark in a final name component and checked the constructor kind already
reported by its inspector. The Lean helpers were unchanged. Job 4932080
found all 71 targets pending. Fresh replay checked 49 theorems, 18
definitions and four constructors against their exact owners with no
source differences and only the permitted axioms. This check preserves
the hypotheses of the individual declarations.
| K848A | abeb0e3abb | 71 | 88 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4934864, record check 4934942. |
| K849A | 7c4474af3c | 66 | 76 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935076, record check 4935138. |
| K849B | 7c4474af3c | 6 | 232 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935077, record check 4935138. |
| K849C | 7c4474af3c | 8 | 289 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935078, record check 4935138. |
| K850A | d3d4bb3114 | 57 | 63 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935117, record check 4935162. |
| K851A | d33b69c411 | 36 | 38 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935624, record check 4935686. |
| K851B | d33b69c411 | 103 | 109 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935625, record check 4935686. |
| K852A | c7d6fa0a9d | 55 | 59 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935932, record check 4939243. |
| K852B | c7d6fa0a9d | 50 | 58 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4935933, record check 4939243. |
| K853A | a329822725 | 48 | 53 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4939408, record check 4939547. |
| K853B | a329822725 | 35 | 38 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4939422, record check 4939547. |
| K853C | a329822725 | 24 | 31 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4939451, record check 4939547. |
| K854A | 0a26bc8cc7 | 33 | 33 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940150, record check 4940650. |
| K854B | 0a26bc8cc7 | 26 | 26 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940149, record check 4940650. |
| K855A | 4f65fc10d2 | 50 | 54 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940749, record check 4940853. |
| K855B | 4f65fc10d2 | 32 | 32 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940756, record check 4940853. |
| K856A | 4f4c5a5fd8 | 34 | 35 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940937, record check 4941374. |
| K856B | 4f4c5a5fd8 | 20 | 22 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4940938, record check 4941374. |
| K857A | 78457b51e1 | 20 | 24 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4941670, record check 4941940. |
| K857B | 78457b51e1 | 16 | 17 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4941690, record check 4941940. |
| K858A | 4e5bd77994 | 23 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942065, record check 4942286. |
| K858B | 4e5bd77994 | 25 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942077, record check 4942286. |
| K859A | 5f2dd67ec5 | 18 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942356, record check 4942435. |
| K859B | 5f2dd67ec5 | 21 | 22 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942358, record check 4942435. |
| K859C | 5f2dd67ec5 | 24 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942355, record check 4942435. |
| K860A | cb81468cd3 | 16 | 16 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942560, record check 4942632. |
| K860B | cb81468cd3 | 17 | 19 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942564, record check 4942632. |
| K860C | cb81468cd3 | 15 | 15 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942559, record check 4942632. |
| K861A | ca57239dac | 30 | 30 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942882, record check 4942917. |
| K861B | ca57239dac | 13 | 13 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942885, record check 4942917. |
| K861C | ca57239dac | 9 | 9 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4942883, record check 4942917. |
| K862A | 24bd614e86 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943018, record check 4943063. |
| K862B | 24bd614e86 | 12 | 12 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943021, record check 4943063. |
| K862C | 24bd614e86 | 21 | 22 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943020, record check 4943063. |
| K863A | accd3ecf9e | 15 | 17 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943390, record check 4943595. |
| K863B | accd3ecf9e | 15 | 15 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943392, record check 4943595. |
| K863C | accd3ecf9e | 17 | 18 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943389, record check 4943595. |
| K863D | accd3ecf9e | 15 | 15 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943398, record check 4943595. |
| K863E | accd3ecf9e | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943391, record check 4943595. |
| K863F | accd3ecf9e | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4943388, record check 4943595. |
| K864A | 900c224fed | 20 | 21 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944103, record check 4944142. |
| K864B | 900c224fed | 19 | 19 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944099, record check 4944142. |
| K864C | 900c224fed | 19 | 19 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944098, record check 4944142. |
| K865A | 0a41c53419 | 25 | 27 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944320, record check 4944396. |
| K865B | 0a41c53419 | 5 | 5 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944321, record check 4944396. |
| K865C | 0a41c53419 | 19 | 19 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944319, record check 4944396. |
| K865D | 0a41c53419 | 21 | 23 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944317, record check 4944396. |
| K865E | 0a41c53419 | 11 | 11 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944318, record check 4944396. |
| K866A | 106eabb610 | 28 | 29 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944565, record check 4944672. |
| K866B | 106eabb610 | 21 | 24 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944593, record check 4944672. |
| K866C | 106eabb610 | 18 | 18 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944594, record check 4944672. |
| K867A | e2cc97d255 | 28 | 28 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944885, record check 4945017. |
| K867B | e2cc97d255 | 19 | 19 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944892, record check 4945017. |
| K867C | e2cc97d255 | 20 | 21 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4944886, record check 4945017. |
| K868A | 266d8c3940 | 30 | 31 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945252, record check 4945314. |
| K868B | 266d8c3940 | 16 | 16 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945249, record check 4945314. |
| K868C | 266d8c3940 | 25 | 28 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945250, record check 4945314. |
| K869A | db45aa927d | 32 | 32 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945456, record check 4945613. |
| K869B | db45aa927d | 23 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945452, record check 4945613. |
| K869C | db45aa927d | 27 | 29 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945453, record check 4945613. |
| K870A | cdd59b3855 | 31 | 34 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945825, record check 4945901. |
| K870B | cdd59b3855 | 26 | 27 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945824, record check 4945901. |
| K870C | cdd59b3855 | 22 | 23 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4945823, record check 4945901. |
| K871A | 86e8e056a2 | 27 | 29 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946016, record check 4946147. |
| K871B | 86e8e056a2 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946018, record check 4946147. |
| K871C | 86e8e056a2 | 32 | 35 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946017, record check 4946147. |
| K871D | 86e8e056a2 | 28 | 29 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946015, record check 4946147. |
| K872A | dc7e0b4126 | 9 | 9 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946253, record check 4946348. |
| K872B | dc7e0b4126 | 20 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946254, record check 4946348. |
| K872C | dc7e0b4126 | 31 | 36 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946251, record check 4946348. |
| K872D | dc7e0b4126 | 20 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946252, record check 4946348. |
| K873A | 699a1939dd | 13 | 13 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946487, record check 4946560. |
| K873B | 699a1939dd | 16 | 16 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946489, record check 4946560. |
| K873C | 699a1939dd | 4 | 4 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946488, record check 4946560. |
| K873D | 699a1939dd | 24 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946479, record check 4946560. |
| K873E | 699a1939dd | 13 | 13 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946485, record check 4946560. |
| K874A | bc69398d07 | 26 | 26 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946669, record check 4946695. |
| K874B | bc69398d07 | 28 | 31 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946659, record check 4946695. |
| K874C | bc69398d07 | 26 | 28 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946660, record check 4946695. |
| K875A | c08d8fdd14 | 18 | 18 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946837, record check 4946863. |
| K875B | c08d8fdd14 | 23 | 23 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946832, record check 4946863. |
| K875C | c08d8fdd14 | 17 | 18 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946833, record check 4946863. |
| K876A | b0c71719fc | 20 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946895, record check 4946912. |
| K876B | b0c71719fc | 25 | 25 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946892, record check 4946912. |
| K876C | b0c71719fc | 21 | 21 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4946893, record check 4946912. |
| K877A | 0caea13a4e | 21 | 22 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947187, record check 4947237. |
| K877B | 0caea13a4e | 24 | 24 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947174, record check 4947237. |
| K877C | 0caea13a4e | 20 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947175, record check 4947237. |
| K877D | 0caea13a4e | 7 | 37 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947188, record check 4947237. |
| K878A | db850f4b94 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947253, record check 4947299. |
| K878B | db850f4b94 | 15 | 15 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947250, record check 4947299. |
| K878C | db850f4b94 | 19 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4947251, record check 4947299. |
| K879A | c2a93ec41e | 20 | 20 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4949124, record check 4949135. |
| K879B | c2a93ec41e | 16 | 16 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4949122, record check 4949135. |
| K879C | c2a93ec41e | 26 | 26 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4949121, record check 4949135. |
| K880A | 0f92beca14 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4949533, record check 4949647. |
| K880B | 0f92beca14 | 10 | 10 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4949511, record check 4949647. |
| K881A | 3f1efa2cb5 | 19 | 23 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950092, record check 4950119. |
| K881B | 3f1efa2cb5 | 6 | 6 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950091, record check 4950119. |
| K882A | 1da537a172 | 12 | 15 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950326, record check 4950504. |
| K882B | 1da537a172 | 8 | 8 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950322, record check 4950504. |
| K883A | 301888c818 | 18 | 21 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950544, record check 4950617. |
| K883B | 301888c818 | 8 | 8 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950543, record check 4950617. |
| K883C | 301888c818 | 6 | 6 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950542, record check 4950617. |
| K884A | c67d373641 | 7 | 7 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950739, record check 4950796. |
| K884B | c67d373641 | 6 | 6 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950738, record check 4950796. |
| K884C | c67d373641 | 8 | 8 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950736, record check 4950796. |
| K884D | c67d373641 | 7 | 7 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4950737, record check 4950796. |
| K885A | 936225c5f6 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951248, record check 4951402. |
| K885B | 936225c5f6 | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951249, record check 4951402. |
| K885C | 936225c5f6 | 4 | 4 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951247, record check 4951402. |
| K885D | 936225c5f6 | 8 | 8 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951246, record check 4951402. |
| K886A | bb802acabb | 2 | 2 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4952037, record check 4952143. |
| K886B | bb802acabb | 2 | 2 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951910, record check 4952143. |
| K886C | bb802acabb | 14 | 14 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951916, record check 4952143. |
| K886D | bb802acabb | 8 | 8 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951923, record check 4952143. |
| K886E | bb802acabb | 10 | 10 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951931, record check 4952143. |
| K886F | bb802acabb | 9 | 9 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951974, record check 4952143. |
| K886G | bb802acabb | 12 | 12 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4951997, record check 4952143. |
| K886H | bb802acabb | 9 | 9 | Lean 4.38.0-rc2 and Mathlib b5d6a12f76. Fresh worker 4952017, record check 4952143. |

K886A proves [self-duality at the full subgroup](joseph/column-duality.md)
for [#888](https://github.com/jiajunma/unipotentrepn/issues/888).
K886C and K886F give the [first integral column](joseph/integral-first.md)
and [unique descent](joseph/integral-range.md) for
[#890](https://github.com/jiajunma/unipotentrepn/issues/890).
K886G compares the [columns across a cell](joseph/integral-cell.md)
for [#891](https://github.com/jiajunma/unipotentrepn/issues/891).
K886B and K886D prove [evaluation](parabolic/radical-evaluation.md)
and a [lifted jet criterion](parabolic/radical-lifted-velocity.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689).
K886E and K886H give [Bochner estimates](lifts/frequency-integrals.md)
and [matrix height control](lifts/frequency-defining-height.md)
for [#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4951826 checked the Lean sources of `bb802acabb36f9194e1110773c0cc57c9e2f1d2c`. Strict coverage, the
library build, Audit on 166,577 declarations in 19,201 modules, Reader
on 68,315 names in 856 chapters and the downstream test passed. All
66 theorems passed fresh kernel replay with only the allowed axioms.
Staging for K886A ran out of node storage in job 4951908 before replay.
Job 4952037 checked the same frozen input on another node.
Job 4952084 compared frozen and integrated sources. Job 4952143
checked the records. Export 4951813 and role audit 4951845 cover
66 unchanged Kimi proof bodies from 85 deliveries, 39 ordinary
statements from 41 deliveries and 27 selected statements. See the
[controller review](../../../sheaf/PRODUCTION.md#integral-columns-and-the-defining-height).

The first degree uses the nonzero rank one formula and the full
Cartan. Comparison across the cell uses the stated line and order
conditions. The geometric inputs and the right quotient application
remain open here. The half trace formula assumes the specified
realization, factorization and jets. The weak cycle remains open.
The compact projection estimate assumes the action, invariant
domain, Bochner formulas, differential identities and support
bounds. It leaves the nonzero projection and the integrated
positive pair open.

K885A and K885B give [real coefficients](joseph/column-duality.md)
and an [embedding criterion](joseph/right-occurrence.md) for
[#888](https://github.com/jiajunma/unipotentrepn/issues/888) and
[#889](https://github.com/jiajunma/unipotentrepn/issues/889).
K885C gives [joint continuity](parabolic/radical-evaluation.md)
for [#689](https://github.com/jiajunma/unipotentrepn/issues/689).
K885D gives the [commutator estimate](lifts/frequency-commutator.md)
for [#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4950812 checked the Lean sources of `936225c5f6776f9a060b9be7b4d1deef64c75895`. Strict coverage,
the library build, Audit on 166,498 declarations in 19,135 modules,
Reader on 68,249 names in 848 chapters and the downstream test
passed. All 40 theorems passed fresh kernel replay with only the
allowed axioms. Job 4951391 compared frozen and integrated sources.
Job 4951402 checked the records. Export 4950798 and role audit 4951076
cover 40 unedited Kimi proof bodies from 48 deliveries, 29 ordinary
Kimi statements from 29 deliveries and 11 selected statements.
See the [controller review](../../../sheaf/PRODUCTION.md#real-coefficients-and-detected-summands).

At the full subgroup, a detected self-dual simple type killed by
the strict image embeds in the right quotient. Self-duality and
occurrence for the particular leading column remain separate.
The evaluation theorem assumes quotient evaluation. The polynomial
estimate retains the differentiated averages, support estimates,
action and domain conditions. The actual weak cycle, projection
nonvanishing and integrated positive pair remain open here.

K884A and K884B give the [forward derivatives](parabolic/radical-forward.md)
and [compact orbit](parabolic/radical-conjugate.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689).
K884C and K884D give the [dyadic estimate](lifts/frequency-polynomial.md)
and [compact path criterion](lifts/frequency-compact-path.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4950696 checked the Lean sources of `c67d373641ff7e48b8b5ad6666840b3a78dcb90a`. Strict coverage,
the library build, Audit on 166,455 declarations in 19,095 modules,
Reader on 68,209 names in 844 chapters and the downstream test
passed. All 28 theorems passed fresh kernel replay with only
the allowed axioms. Job 4950788 compared the frozen and integrated
sources. Job 4950796 checked the exact records. Export 4950691 and
role audit 4950721 cover 28 Kimi proofs from 32 deliveries and
19 ordinary Kimi statements from 20 deliveries. Codex supplied
nine selected statements. See the
[controller review](../../../sheaf/PRODUCTION.md#forward-derivatives-and-compact-paths).

The coefficient of the normalized section derivative is computed
on the compact orbit of the trace matrix. Its invariance under
the covering kernel does not remove the kernel action on sections.
The concrete covering, factorizations, jets, operator conditions
and weak cycle comparison still need proofs. The polynomial estimate
holds at every radius under the stated path, multiplicity, operator
and nonvanishing hypotheses. Positivity after integration remains
a separate input.

K883A, K883B and K883C check [dual multiplicities](joseph/symmetric-dual.md)
for [#887](https://github.com/jiajunma/unipotentrepn/issues/887),
[the radical basis](parabolic/radical-orthonormal.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[finite selection](lifts/frequency-sampling.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4950374 checked the Lean sources of `301888c8188d6e0c98fafc3e104d3c4a37989e50`. Strict coverage,
the library build, Audit on 166,426 declarations in 19,067 modules,
Reader on 68,181 names in 840 chapters and the downstream test
passed. All 35 declarations passed fresh kernel replay with only
the allowed axioms. Job 4950616 compared the frozen and integrated
sources. Job 4950617 checked the exact records. Export 4950336 and
role audit 4950562 cover five definitions and 30 Kimi proofs from
35 deliveries. Kimi supplied 18 ordinary statements in 19 deliveries.
Codex supplied 12 selected statements. See the
[controller review](../../../sheaf/PRODUCTION.md#dual-multiplicities-the-radical-basis-and-common-selection).

The polynomial isomorphism is explicit for each invariant form,
including degree zero. The right exclusion retains full integral
subgroup and the rank, order, line and dual inequivalence conditions.
The orthonormal frame follows from the two grades. The actual cover,
factorization and jets and the weak cycle comparison remain open.
Selection uses the given common domain and symmetric test operators
with the stated estimates. Integration of the positive pair remains
a separate input.

K882A and K882B check [the actual right quotient](joseph/right-quotient.md)
for [#886](https://github.com/jiajunma/unipotentrepn/issues/886)
and [the first output](lifts/frequency-output.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4950173 checked the sources of `1da537a172118c6eded3d71fe3e17227b027aa02`. Strict coverage, the
library build, Audit on 166,381 declarations in 19,035 modules, Reader
on 68,146 names in 837 chapters and the downstream test passed.
All 23 declarations passed fresh replay with only the allowed axioms.
Job 4950425 compared the frozen and integrated sources. Job 4950504
checked the exact records. Export 4950093 and role audit 4950223
cover four definitions and 19 Kimi proofs from 23 deliveries.
Kimi supplied 12 ordinary statements in 13 deliveries. Codex
supplied seven selected statements. One interrupted service call
returned no candidate. See the
[controller review](../../../sheaf/PRODUCTION.md#the-right-quotient-and-the-first-output).

The lift works at every integral subgroup. Support of the dual
uses the full integral group. Exclusion for the dual retains the
rank, line and order conditions. Comparing the original type and
the geometric data are separate steps. A single tail suffices for
the normalized units and the shorter words on the invariant domain.
Constructing the test operators and establishing the domain,
covariance, scalar equations and positive pairing remain open here.

K881A and K881B check [the frame determinant](parabolic/radical-frame-determinant.md)
for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [the common domain](lifts/frequency-domain.md)
for [#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4949851 checked the sources of `3f1efa2cb57b16fa5c4e27a5b67cb7490e448fb0`. Strict coverage, the
library build, Audit on 166,354 declarations in 19,015 modules, Reader
on 68,123 names in 835 chapters and the downstream test passed.
All 29 declarations passed fresh replay with only the allowed axioms.
Job 4950112 compared the frozen and integrated sources. Job 4950119
checked the exact records. Export 4949857 and role audit 4950013
cover five definitions, 24 Kimi proofs from 29 deliveries, 12 ordinary
Kimi statements from 12 deliveries and 12 selected statements by Codex.
See the [controller review](../../../sheaf/PRODUCTION.md#the-radical-determinant-and-the-common-domain).

For the specified real orthonormal frame, the shear has absolute
determinant one. The frame computes the modulus in the given chart
for all sections satisfying the factored jet hypotheses. Construction
of the frame, the actual cover and jets and the cycle comparison are
separate. The common invariant domain result transfers the derivative
bounds to the Hilbert space and rules out the simultaneous witnesses
under covariance, the scalar identities and the word bounds. The
projection, construction of the witnesses and integrated positivity
remain separate inputs.

K880A and K880B check [the right dual](joseph/right-dual.md)
for [#885](https://github.com/jiajunma/unipotentrepn/issues/885)
and [real contraction](lifts/frequency-contraction.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4949384 checked the sources of `0f92beca14ea85de91b3adaad0a97367ac603db0`. Strict coverage, the
library build, Audit on 166,314 declarations in 18,990 modules, Reader
on 68,094 names in 833 chapters and the downstream test passed.
All 24 theorems passed fresh replay with only the allowed axioms.
Job 4949624 compared the frozen and integrated sources. Job 4949647
checked the exact records. Export 4949491 and role audit 4949500
cover 24 Kimi proofs from 32 deliveries, 14 ordinary Kimi statements
from 14 deliveries and 10 selected statements by Codex. See the
[controller review](../../../sheaf/PRODUCTION.md#right-duals-and-real-contraction).

For the full integral group a nonzero intertwiner into the principal
span detects the dual type. The separation bound still requires
the line, order and rank hypotheses. Passage from the quotient,
comparison of first degrees and identification of the geometric
data remain separate. The contraction argument excludes the
simultaneous scaled witnesses under the stated operator,
trace and transport hypotheses. Construction of the witnesses,
projection nonvanishing and integrated positivity remain open here.

K879A through K879C check
[the first column](joseph/first-column.md) and
[degree separation](joseph/degree-separation.md) for
[#883](https://github.com/jiajunma/unipotentrepn/issues/883) and
[#884](https://github.com/jiajunma/unipotentrepn/issues/884),
[the product modulus](parabolic/product-modulus.md) and
[normalized sections](parabolic/power-normalization.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689),
and [trace words](lifts/frequency-traces.md) and
[conjugation](lifts/frequency-conjugates.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4949085 checked the sources of `c2a93ec41e1fdf33f28d6e0a69f1e76bf81a4384`. Strict coverage, the
library build, Audit on 166,290 declarations in 18,966 modules, Reader
on 68,070 names in 831 chapters and the downstream test passed.
All 62 declarations passed fresh replay with only the three allowed
axioms. Job 4949133 checked the matching sources and 4949135 checked
the exact records. Export 4949096 and role audit 4949115 cover 62
Kimi proofs from 82 deliveries, 38 ordinary Kimi statements from
39 deliveries and 24 selected statements by Codex. See the
[controller review](../../../sheaf/PRODUCTION.md#column-types-and-normalized-sections).

The first column has the specified first degree. At full integral
group the other supported simple types have no occurrence through
that degree under the order, rank and line hypotheses. Dual support is
tracked in [#885](https://github.com/jiajunma/unipotentrepn/issues/885).
The modulus and compact action are for the given power chart, lifting
and Haar hypotheses. The classical frames, jets and weak cycle
identity remain open. For the given scaled words and conjugated
vectors the trace powers vanish and every conjugate has a large
coordinate. The scalar equations, bounds, production of the vectors
and the integrated pair in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) are
separate inputs.

K878A through K878C check [the first homogeneous block](joseph/homogeneous-cell.md)
for [#882](https://github.com/jiajunma/unipotentrepn/issues/882),
[both product translations](parabolic/product-translations.md)
for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [ordered expectations](lifts/frequency-words.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).

Job 4947197 checked the sources of `db850f4b947731ae013d71a4b950c642a0e7ed5e`. Strict coverage, the
library build, Audit on 166,222 declarations in 18,904 modules, Reader
on 68,008 names in 825 chapters and the downstream test passed.
All 49 declarations passed fresh replay under the three allowed
axioms. Job 4947289 checked the matching sources and 4947299 checked
the exact records. SHEAF 4947095, export 4947189 and role audit
4947259 identify 47 Kimi proofs from 51 deliveries and 28 ordinary
Kimi statements from 29 deliveries. Codex supplied 19 selected
statements and two definitions. See the
[controller review](../../../sheaf/PRODUCTION.md#the-first-block-and-two-translations).

The actual paths are internal to the cell. At full integral group
the first image and kernel statements use the strict growth and
rank and line hypotheses. The common simple type is tracked in
[#883](https://github.com/jiajunma/unipotentrepn/issues/883). The
translation identities use the given skew spaces and lift data.
Computing the modulus on the classical frames and passing to weak
cycles remain open. The top symbol result uses the specified
scalar equation, skew action, unit vectors, approximate eigenvalue
limits and shorter word bounds. The action and those estimates,
the trace calculation and the positive integrated pair in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
are separate inputs to the application.

K877A through K877C check [the two actual basal spans](joseph/basal-split.md)
for [#881](https://github.com/jiajunma/unipotentrepn/issues/881),
[the product homeomorphism](parabolic/levi-homeomorphism.md)
for [#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[the frequency sequence](lifts/frequency-sequence.md)
for [#809](https://github.com/jiajunma/unipotentrepn/issues/809).
K877D rechecks the 37 declarations in Detection and its six
downstream owners after removing the unused Verma multiplicity
instance from the two principal stability signatures. The earlier
authors and proof bodies are unchanged. The root import is included
in the build and Audit.

Job 4947089 checked the sources of `0caea13a4eaa89a11dae8e28f6b420e5d10f772b` with strict coverage, the
library build, Audit on 166,167 declarations in 18,856 modules, Reader on
67,959 names in 822 chapters and the downstream test. All 103 targets
passed fresh replay with only the allowed axioms. Jobs 4947225 and
4947237 checked the source comparison and the records. SHEAF 4946909
and 4947066, export 4947087 and attribution check 4947132 give 63
Kimi proofs in 74 deliveries and 42 ordinary Kimi statements in
43 deliveries. Codex supplied 21 selected statements and three
definitions. See the [controller review](../../../sheaf/PRODUCTION.md#basal-stability-and-the-lifted-chart)
for the two unchanged rechecks and the archived resource failure.

The actual principal span splits into the cell and strict spans.
The right action is integral. The full right ideal assertion needs
the full integral group. [#882](https://github.com/jiajunma/unipotentrepn/issues/882)
applies this reduction on the first homogeneous space. The lift
requires the stated real slices, group preimages and lift data.
The two translations and weak cycles remain separate. The sequence
uses the given uniform estimates and first positive output.
The action, projection, estimates and the positive pair in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
still need their application proofs.

K876A through K876C cover [the first matrix block](joseph/path-block.md)
for [#880](https://github.com/jiajunma/unipotentrepn/issues/880),
[the diagonal action](parabolic/levi-action.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[finite selection](lifts/joint-selection.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4946848 checked the sources of `b0c71719fc5a0ad884a422bde528646c9fcf435b` with strict coverage, the
library build, Audit on 166,096 declarations in 18,791 modules, Reader on
67,893 names in 819 chapters and the downstream test. All 66 targets
passed fresh replay with only the allowed axioms. Jobs 4946905 and
4946912 checked the source comparison and records.

SHEAF 4946757, export 4946847 and attribution audit 4946884 cover
64 Kimi proofs in 68 deliveries and 35 ordinary statements in 35
deliveries. Codex supplied 29 key statements and two definitions.
The [controller review](../../../sheaf/PRODUCTION.md#the-first-block-the-diagonal-and-finite-selection)
records the withdrawal of a duplicate before dispatch and the
separate check of repeated compilation records.

The first block uses a two-sided span, a family with rank-one
action, the line condition along paths and strict vanishing.
[#881](https://github.com/jiajunma/unipotentrepn/issues/881) addresses
the actual basal spans. The real diagonal acts on the full skew
slices. Lifting uses the stated central fibre and choices of lifts.
The specified parabolic, cover and modulus still require comparison.
Selection on a finite symmetric family uses the uniform bounds and
commutator estimates. Passing to increasing indices and obtaining
the estimates on the given action remain separate. The positive pair
application still needs [#808](https://github.com/jiajunma/unipotentrepn/issues/808).

K875A through K875C cover [the column path test](joseph/column-paths.md)
for [#879](https://github.com/jiajunma/unipotentrepn/issues/879),
[the power lift](parabolic/radical-power.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[the Rayleigh threshold](lifts/rayleigh-threshold.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4946737 checked the sources of `c08d8fdd141b980a32719e59a93efa6d56abb28b` by strict coverage, the
library build, Audit on 166,027 declarations in 18,725 modules, Reader on
67,827 names in 816 chapters and the downstream test. All 59 targets
passed fresh kernel replay with only the permitted axioms.
Jobs 4946861 and 4946863 checked the source comparison and records.

SHEAF 4946584 and 4946714, export 4946727 and attribution audit
4946791 cover 56 Kimi proofs in 57 deliveries and 30 ordinary
statements in 30 deliveries. Codex supplied 26 key statements
and three definitions. The [resource review](../../../sheaf/PRODUCTION.md#the-column-paths-and-the-continuous-radical-product)
records the original and adjusted hashes for `InducedCoverLaw`.
Its locally scoped transparency attribute preserved the declaration
and proof. Read-only check 4946703 made no new request.

Under the rank-one hypotheses the sandwich is tested in the
representation. Directness holds for pairwise different spaces.
Verifying the row or column condition on the signed basal arrows
and the geometric comparison remain open. The lift requires the
specified discrete central fibre, exponent, sections and coordinate
law. Its application needs the concrete group, conjugation action
and modulus. The selection extends an attainable family of errors
stable under normalized perturbation. The concrete stability, full
list and exceptional sequence argument remain open. Integration
in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
is still needed for the application to the positive pair.

K874A through K874C cover [the rank-one column](joseph/rank-column.md) for
[#878](https://github.com/jiajunma/unipotentrepn/issues/878),
[the actual diagonal](parabolic/levi-diagonal.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[one symmetric perturbation](lifts/rayleigh-step.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4946553 checked the sources of `bc69398d0789cad003fd469c1176b2d1012bc4f0` by strict coverage, the
library build, Audit on 165,966 declarations in 18,667 modules, Reader on
67,768 names in 813 chapters and the downstream test. All 85 targets
passed fresh kernel replay with only the permitted axioms.
Jobs 4946690 and 4946695 checked the source comparison and records.

SHEAF 4946422 and 4946539, export 4946552 and attribution audit
4946589 cover 77 Kimi proofs in 93 deliveries and 54 ordinary statements
in 54 deliveries. Codex supplied 23 key statements and eight definitions.
The [review](../../../sheaf/PRODUCTION.md#a-single-column-and-the-first-symmetric-step)
accounts separately for the four proof failures on the retired map
equality. Evaluation at a normalized vector gives multiplicity one.

The simple column and the equality criterion require rank one on the
whole representation, with no condition on the value of the row at
its generator. The signed basal identities, specialness and other
components are open. In a given real graded frame the upper isometry
has unique diagonal and radical factors. The identification of the
frame, passage to the specified cover and normalized induction are
open. The symmetric step bounds a residual from the two expectations
and controls old errors under explicit norm and commutator bounds.
Selecting the full family and excluding the exceptional sequence are
open. The unitary representation and nonzero observation remain inputs
to that branch, with [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
required before applying the bound in the positive form argument.

K873A through K873E cover [Verma translations](joseph/verma-translations.md)
and [incomplete rows](joseph/incomplete-rows.md) for
[#877](https://github.com/jiajunma/unipotentrepn/issues/877),
[the upper isometry chart](parabolic/matrix-radical.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[the common compact image](lifts/common-column-image.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4946401 checked the sources of `699a1939dd60490fb78e712961fa84c3dd6af1c3` by strict coverage, the
library build, Audit on 165,865 declarations in 18,587 modules, Reader on
67,683 names in 810 chapters and the downstream test. All 71 targets
passed fresh kernel replay with only the permitted axioms. Jobs
4946545 and 4946560 checked the source comparison and records.

SHEAF 4946250 and 4946347, export 4946395 and attribution audit 4946414
cover 69 Kimi proofs in 77 deliveries and 36 ordinary statements in
36 deliveries. Codex supplied 33 key statements and two definitions.
The [review](../../../sheaf/PRODUCTION.md#two-verma-actions-and-the-real-upper-chart)
accounts for the retired scalar helper, the restored imports and the
duplicate declaration name in the first integration build 4946396.
The new matrix transport theorem has a separate namespace and both
callers open it. The statements and proofs are unchanged.

The actions are identified in the given Verma basis. The central
comparison uses the specified split row hypotheses on the sum of
left spans. Stability under right translations, the geometric kernel
and the special constituent still require proofs. On the full real
unit diagonal locus the graded frame hypotheses give a bijective
radical chart and both translation laws for the pushed product measure.
The frame, cover, Haar normalization and induction comparison are open.
The fixed-radius observation and dyadic alternative use the given
unitary action, finite compact multiplicities, a faithful finite
compact model, the nonzero projection and displacement hypotheses.
The exceptional branch is open. The integral in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) is a
separate prerequisite to the positive form application.

K872A through K872D cover [the first operator and central projection](joseph/projected-degree.md)
for [#876](https://github.com/jiajunma/unipotentrepn/issues/876),
[the three matrix levels](parabolic/three-grades.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[positive column mass](lifts/column-mass.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4946194 checked the sources of `dc7e0b4126d1ace37d309a4b4bd39a2bbd36ed00` by strict coverage, the
library build, Audit on 165,785 declarations in 18,517 modules, Reader on
67,612 names in 805 chapters and the downstream test. All 85 targets
passed fresh kernel replay with only the permitted axioms. Jobs
4946341 and 4946348 checked the source comparison and records.

SHEAF 4946010 and 4946156, export 4946191 and attribution audit 4946224
cover 78 Kimi proofs in 90 deliveries and 47 ordinary statements in
47 deliveries. Codex supplied 31 key statements and seven definitions.
The [review](../../../sheaf/PRODUCTION.md#the-first-operator-and-the-three-matrix-levels)
accounts separately for eight failed proofs on two retired helpers.

The first degree is characterized by the first nonzero homogeneous
operator. The central column of a supported element agrees with the
section of its restriction under the specified row hypotheses.
Neither the existence of that degree in the application nor the
geometric identification of the strict kernel follows. The chart
multiplication is verified on the graded real skew subspaces. The
measure calculation in these coordinates is written only. The group
comparison, cover and determinant are open. A faithful compact
matrix model with continuous basis orbits gives a normalized test
for each identity neighborhood. A common finite image, the given
action and nonzero observation, frequency control and the integral
in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
remain separate.

K871A through K871D cover [powers](joseph/power-column.md) and
[the Verma element](joseph/verma-action.md) for
[#875](https://github.com/jiajunma/unipotentrepn/issues/875),
[the moving flag](parabolic/projector-flag.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[column evaluation](lifts/projected-evaluation.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4945948 checked the sources of `86e8e056a299e01e5119d0bd697ea32d0a927244` by strict coverage,
the library build, Audit on 165,672 declarations in 18,437 modules, Reader
on 67,527 names in 801 chapters and the downstream test. Fresh kernel
replay checked all 107 declarations with only the permitted axioms.
Jobs 4946146 and 4946147 checked the source comparison and records.

SHEAF 4945709 and 4945895, export 4945945 and attribution audit 4945999
cover 97 Kimi proofs in 103 deliveries and 62 ordinary statements in 65
deliveries. Codex supplied 35 key statements and ten definitions.
The [recovery record](../../../sheaf/PRODUCTION.md#the-verma-action-and-the-moving-flag)
accounts for two retired auxiliaries and their eight failed proofs.

Pure powers detect the operator on each homogeneous space. In the
specified coherent family the Verma action reads the numerator.
Identifying the basal rows, the strict space and the special
constituent remains open. The compact Iwasawa flag requires the
stabilizer, full rank, factorization and scalar laws in the given
group. The actual parabolic, induction and associated cycle comparison
remain open. The real linear column operator gives a finite orbit
span for each output. The mass bound, uniform estimates, multiplicity
hypotheses, nonzero projection and the integral in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
remain separate.

K870A through K870C cover [the supported quotient](joseph/supported-quotient.md)
in [#874](https://github.com/jiajunma/unipotentrepn/issues/874),
[the modulus comparison](parabolic/modulus-comparison.md) in
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[simultaneous projections](lifts/simultaneous-projection.md) in
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4945692 verified the sources of `cdd59b38555da230deeedab832039fe7544edaa9` by strict coverage,
the library build, Audit on 165,550 declarations in 18,336 modules, Reader
on 67,420 names in 797 chapters and the downstream test.
Fresh kernel replay checked all 84 declarations with only the permitted
axioms. Jobs 4945900 and 4945901 checked source comparison and records.

SHEAF 4945446 and 4945630, export 4945690 and audit 4945788 cover
76 Kimi proofs in 91 deliveries and 43 ordinary statements in 45
deliveries. Codex supplied 33 key statements and eight definitions.
The [fourth-attempt review](../../../sheaf/PRODUCTION.md#restriction-to-the-supported-quotient)
accounts separately for eight exhausted deliveries on two auxiliaries.

A full ambient row action now gives a restriction and explicit section
on the strict quotient. Identifying the actual basal rows, both quotient
actions and the geometric kernel remains open. The determinant identifies
the specified parabolic modulus under the chart, Haar and covariance
hypotheses. The actual factorizations and determinant calculations,
the induced module comparison and the cycle formula remain open.
Two orthogonal projections give the joint real convex hull under the
given isometric actions. Applying this to columns, proving a positive
normalization, checking the specified unitary representation, nonzero
projection, bounds and the positive pairing in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) remain separate.

K869A through K869C cover [common kernel support](joseph/common-kernel.md)
in [#873](https://github.com/jiajunma/unipotentrepn/issues/873),
[triangular translations and the Levi-first measure](parabolic/triangular-haar.md)
in [#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[unitary Hilbert columns](lifts/column-isometry.md) in
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4945365 verified the sources of `db45aa927d43112e51ee09b35dad8c2734f045d5` by strict coverage,
the library build, Audit on 165,449 declarations in 18,257 modules, Reader
on 67,336 names in 794 chapters and the downstream test. Fresh kernel
replay passed on all 86 declarations with only the permitted axioms.
Jobs 4945565 and 4945613 checked source comparison and records.

SHEAF 4945190 retained the 71 checked nodes of K868. Export 4945345
matched each parent to the earlier sources and selected 82 new
modules. The 54 new Kimi jobs delivered 79 proofs in 86 attempts
and 46 ordinary statements in 47 attempts. The seven proof retries
and one statement retry succeeded on the second attempt. Codex supplied
33 key statements and seven definitions. Audit 4945439 verified attribution.

The common kernel characterizes support for individual lifts and
for all columns. A split coordinate model needs every label and admits
a selection of one representative per label. Descent to the strict
quotient and the actual basal coordinates remain separate. The
translation laws for a triangular layer yield right scaling by the
forward absolute determinant under the stated coordinate identities.
The parabolic charts, their determinants, the section comparison and
the cycle formula remain open. The Hilbert sum has the specified
conjugation action and evaluation. The simultaneous projections,
positive scalar, specified action and nonzero projection, bounds and
the positive pairing in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
are still required.

K868A through K868C cover [support in the individual left spans](joseph/row-ideal.md)
in [#872](https://github.com/jiajunma/unipotentrepn/issues/872),
[polar decomposition and Haar measure](parabolic/polar-haar.md) in
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [simultaneous column tests](lifts/coefficient-action.md) in
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4945153 checked the sources of `266d8c394094f3d10f4e32096f226b7fd68c483f` with strict coverage,
the library build, Audit on 165,347 declarations in 18,175 modules,
Reader on 67,250 names in 791 chapters and a downstream test.
All 75 declarations passed fresh kernel replay with only the permitted
axioms. Jobs 4945301 and 4945314 checked source identity and the records.

SHEAF 4945035 retained all 58 verified nodes of 4944882. The two
controllers used 84 Kimi jobs with 133 unique requests. Export 4945152
and audit 4945234 matched 68 proofs in 73 deliveries, 47 ordinary
statements in 47 deliveries, 21 Codex key statements and seven definitions.
The [production record](../../../sheaf/PRODUCTION.md) accounts for the
13 archived requests of JRowAlgebra, JRowLeft and JRowExtend.
The revised argument uses linear maps of modules, the standard basis and
the simultaneous formula for two-sided multiplication.

A rank-one action on the full representation gives the individual
support of each column. Actual basal rows and geometric comparison
remain open. The polar criterion gives two-sided Haar and inversion
invariance under the stated hypotheses on the group or covering map.
The actual decompositions, parabolic measure, section maps, derivatives
and weak cycle formula still require proof. A single finite matrix test
now gives simultaneous scalar and vector translates. The specified
unitary action, nonzero projection, approximation and frequency bounds
remain separate. The positive pairing in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
is still required for the full frequency statement.

K867A through K867C cover [the assembled column](joseph/generated-lift.md)
in [#871](https://github.com/jiajunma/unipotentrepn/issues/871),
[the actual inverse](parabolic/inverse-jet.md) in
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [the defining height](lifts/matrix-height.md)
in [#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4944848 checked the sources of `e2cc97d2554ced771c96d690ff2441bd84290a8f` with strict coverage, the
library build, Audit on 165,260 declarations in 18,104 modules, Reader on
67,175 names in 788 chapters and a downstream test. The 68 declarations
passed fresh replay with only the permitted axioms. Jobs 4944970 and
4945017 checked source identity and the replay records.

SHEAF 4944592 and 4944793 retained the 67 checked nodes of 4944324.
Export 4944847 matched all parents and covered 122 jobs and 224 requests
across the three controllers. The new work used 61 jobs and 120 requests.
Audit 4944871 checked 64 Kimi proofs in 74 deliveries and 45 ordinary
statements in 46 deliveries. Codex supplied 19 key statements and four
definitions. The [production record](../../../sheaf/PRODUCTION.md)
identifies the exact original requests and local group inverse notation
used for UFHSMul and UFHSRight. The latter kept its four deliveries.

The finite group column now acts on the generated summand and the
entire target with a simple subgroup type of multiplicity one.
Individual left spans and the geometric comparison remain separate.
The actual matrix inverse has the negative jet from the forward jet
alone. The projected curve, frame, determinant comparison, remaining
section terms and weak cycle formula are still required. The matrix
height uses the given monoid homomorphism and the unitary identity on
the compact image. The compact test still requires the given unitary
action and projection. Simultaneous approximation, the nonzero image,
frequency estimates and the positive pairing in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) remain open.

K866A through K866C cover the [subgroup algebra lift](joseph/subgroup-lift.md)
for [#871](https://github.com/jiajunma/unipotentrepn/issues/871),
the [real adjoint entries](parabolic/adjoint-entries.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [translation of the compact test](lifts/height-change.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4944432 checked the sources of `106eabb61098ede5cdc1881a63bf054e22adb4ec` with strict coverage, the
library build, Audit on 165,166 declarations in 18,037 modules, Reader on
67,107 names in 785 chapters and a downstream test. All 71 declarations
were freshly replayed with only the permitted axioms. Jobs 4944665
and 4944672 checked source identity and the replay records.

SHEAF 4944324 completed 67 nodes. Export 4944420 checked all 61 jobs
and 104 Kimi requests. Audit 4944538 verified 64 Kimi proofs from 66
proof deliveries and 38 ordinary statements from 38 statement deliveries.
Codex supplied the 26 key statements and seven definitions.

The explicit matrix element kills inequivalent simple types. On a
nonzero multiplicity-one occurrence its action uses an equivariant
retraction. Assembly on the generated summand and geometric identification
remain separate. The multiplier jet still uses the projected factors,
opposite entry derivatives, an orthonormal frame, the skew difference
and a local determinant comparison. The other section terms and the
associated cycle require further work. The compact test uses the
given unitary action, contractive projection, height and exponent.
The simultaneous mean and the frequency bound remain conditional.
The positive pairing in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
is still needed.

K865A through K865E cover [both actions](joseph/block-transport.md)
and the [generated summand](joseph/generated-splitting.md) for
[#870](https://github.com/jiajunma/unipotentrepn/issues/870),
the [closed parabolic slice](parabolic/haar-slice.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and the [finite coefficient](lifts/matrix-test.md) for powers of the
real trace peak before UF3 in [#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4944237 checked the sources of `0a41c53419627202c633bffc288594fd47b0e91a` with strict coverage, the
library build, Audit on 165,070 declarations in 17,970 modules, Reader on
67,036 names in 782 chapters and a downstream test. Fresh workers
replayed all 85 declarations with only the permitted axioms. Jobs
4944390 and 4944396 checked source identity and exact replay records.

SHEAF controllers 4943367, 4943594, 4943998 and 4944138 supplied
the proof history. Export 4944194 matched the 58 previously published
parent modules and selected 81 new modules. Audit 4944307 checked
79 Kimi proofs from 89 proof deliveries and 45 ordinary statements
from 46 statement deliveries. Codex supplied 34 key statements and
six definitions. The [two exhausted proof roles](../../../sheaf/PRODUCTION.md#the-real-trace-and-the-measurable-compact-product)
are excluded from these counts.

The generated simple summand needs a nonzero occurrence of a simple
type with multiplicity one and compatible coset coordinates. Its group
algebra lift is [#871](https://github.com/jiajunma/unipotentrepn/issues/871).
The compact normalization uses a second countable group, flag, Haar
and modulus data and a closed stable slice. Actual induction derivatives
and associated cycles remain open. The coefficient uses a continuous
action in a finite nonempty orthonormal basis. The strict peak also
needs faithfulness. The simultaneous projections, translation bounds,
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) and the
application to the specified unitary action are separate.

K864A, K864B and K864C cover the [explicit linear section](joseph/split-block.md)
for [#870](https://github.com/jiajunma/unipotentrepn/issues/870),
the [chosen decomposition](parabolic/slice-change.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
the [peak and trace formula](lifts/trace-peak.md) before UF3 for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4943834 checked the sources of `900c224fedea2da9904c52493ef983ec9770462b` with strict coverage,
the library build, Audit on 164,975 declarations in 17,889 modules, Reader
on 66,951 names in 777 chapters and a downstream test. Fresh workers
replayed all 59 declarations with only the permitted axioms. Jobs
4944135 and 4944142 checked source identity and exact replay records.

SHEAF jobs 4943367 and 4943594 supplied this scope. Export 4943993
matched the earlier selection from 4943830. Audit 4944066 verified 56
Kimi proofs from 58 proof attempts and 36 ordinary statements on
their first attempts. Codex supplied 20 key statements and three
definitions. The [two retired proofs](../../../sheaf/PRODUCTION.md#continuity-and-the-real-trace-of-the-peak)
remain exhausted and excluded from these counts.

For the section the subgroup source has positive dimension and a
specified equivariant retraction. The group action and application
to the generated copy are separate. The normalized decomposition
assumes a compact orbit model, an invariant fibre probability and a
stable unique slice with measurable compact translations. The concrete
induction data and the weak cycle calculation remain open. A finite
nonempty orthonormal basis for a faithful action with continuous
orbit maps supplies the strict peak and power selection. The complex
coefficient, projection estimates and final application still require
proof on the specified representation.

K863A, K863B, K863C, K863D, K863E and K863F cover the
[tensor image](joseph/tensor-image.md) for [#869](https://github.com/jiajunma/unipotentrepn/issues/869),
[compact factors](parabolic/full-factors.md) for [#689](https://github.com/jiajunma/unipotentrepn/issues/689),
[orthogonal projection](lifts/orbit-minimum.md) for [#809](https://github.com/jiajunma/unipotentrepn/issues/809),
the [sum of projections](joseph/coset-projector.md) for [#870](https://github.com/jiajunma/unipotentrepn/issues/870),
the [fibre integral](parabolic/fibre-averaging.md) and [power concentration](lifts/concentrated-power.md)
at `accd3ecf9e93fcafa02daea98102a25f8be69ce4`. Job 4943240 passed strict coverage, the library build,
Audit with 164,892 declarations in 17,831 modules, Reader with 66,892
distinct names in 774 chapters and the downstream test. All 93
declarations passed fresh replay with only the permitted axioms.
Job 4943592 compared the frozen inputs. Job 4943595 generated the
reviewed records. These checks use type hashes without separate
statement specifications.

Controllers 4942902, 4943052 and 4943191 completed a cumulative
384 nodes. Audit 4943228 checked the 294 previous modules and
exported the next 90. Job 4943358 matched 87 Kimi proofs to the
original bodies. They took 101 proof attempts. The 45 ordinary
statements took 46 attempts. Codex supplied 42 key statements and
six definitions. The separate statement and four failed proofs
of `JProjectDimension` remain in the [review log](../../../sheaf/PRODUCTION.md#the-scalar-projection-on-a-simple-target).
They are excluded from these verified totals. The normalized trace
lemma applies in every dimension.

Both actions on the generated tensor copy and the sum over cosets
hold for the indicated finite groups. The image comparison needs a
nonzero intertwiner and multiplicity one. The projection identity
needs a split subgroup embedding. The geometric cell comparison and
the identification of the special type remain open. For induction
the full compact bijection requires a unique invariant slice. The
change of measure uses an existing lift with that density. For the
projection estimate the fixed vector is obtained in a real Hilbert
space. The concentration calculation requires a strict peak and
translated linear observations with a common value at the limit.
These hypotheses still have to be supplied in the application.

K862A, K862B and K862C cover the [matrix span](joseph/matrix-image.md)
for [#868](https://github.com/jiajunma/unipotentrepn/issues/868),
the [trace term](parabolic/modulus-trace.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
the [simultaneous approximation](lifts/simultaneous.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809) at
`24bd614e8688f371ddb2081265a8f47fc1af4ca7`. Job 4942906 passed strict coverage, the library build,
the audit of 164,737 declarations in 17,741 modules, Reader with 66,799
distinct names in 768 chapters and the downstream test. All 48
declarations passed fresh replay with only the allowed axioms.
Job 4943060 compared the frozen inputs. Job 4943063 generated the
reviewed records. These checks use type hashes without separate
statement specifications.

Controller 4942776 finished 294 nodes. Job 4942873 checked the 247
predecessors and exported 47 new modules. Job 4942947 matched all 46
published Kimi proofs to their original bodies. They used 49 proof
attempts. The 25 ordinary statements took 26 attempts. Codex supplied
21 key statements and two definitions.

The matrix comparison holds on the generated simple summand with
the given multiplicity one. Its application to
the geometric cell requires the type and the two actions. For an
absolute determinant at the identity the normalizing term is one half
the trace of the derivative matrix. The group model and the indicated
derivative and continuity hypotheses are still required. The finite
image estimate uses a simultaneous convex mean, concentrated weights,
small translations and evaluations of compact intertwiners for one
finite type. Constructing the inputs and integrating the positive
pair remain separate steps toward the application.

K861A, K861B and K861C cover the [generated constituent](joseph/generated.md)
for [#867](https://github.com/jiajunma/unipotentrepn/issues/867),
the [half-modulus derivative](parabolic/half-modulus.md) for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
the [weighted projection criterion](lifts/applied-test.md) for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809) at
`ca57239dac62afef7bc70c7d11e35585b436b2aa`. Job 4942773 passed strict coverage, the library build,
the audit of 164,687 declarations in 17,694 modules, Reader with 66,751
distinct names in 765 chapters and the downstream test. All 52
declarations passed fresh replay and the frozen source comparison
in job 4942913 with only the allowed axioms. The checks compare type
hashes without separate statement specifications.

Controller 4942558 finished 247 nodes. Job 4942759 checked the 195
predecessors and exported 52 new modules. Job 4942869 checked every
published Kimi body. The 51 proofs took 68 proof attempts and the
26 ordinary statements took 26 statement attempts. Codex supplied
25 key statements and one definition. Four additional proof attempts
on `JGenerateCorestrict` in 4942367 remain exhausted. They are
excluded from verified totals. The [postcomposition criterion](joseph/post-range.md)
proves a general image theorem using cancellation and a linear section.

The polynomial application gives `IsJ` for the specified injective
embeddings and simple input of multiplicity one at first occurrence.
Identification of the geometric cell and its special type remains open.
The normalized differential assumes the model and the specified limits
for the modulus, Levi and compact factors and the orbit. The weighted
estimate assumes a given irreducible unitary action with a nonzero
contractive test and the finite-image approximation. It gives a
dyadic alternative. It does not yet exclude the bad sequence.

K860A, K860B and K860C cover [principal spans](joseph/coset-basis.md),
[the differential of a factored section](parabolic/section-derivative.md)
and [a finite-dimensional image at fixed radius](lifts/fixed-image.md)
at `cb81468cd32fc720ac9f34123da2aa5cb345e96b` for [#865](https://github.com/jiajunma/unipotentrepn/issues/865),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4942410 passed the root build, strict coverage, the audit of 164,632
declarations in 17,642 modules, Reader with 66,699 distinct names in
762 chapters and the downstream test. Job 4942597 compared the frozen
inputs with the integrated sources. All 50 targets passed fresh replay
with only the permitted axioms. The replay checks type hashes without
separate statement specifications.

Controller 4941981 preserved all 147 predecessors of the new 48
modules. Job 4942279 verified that comparison. Job 4942552 matched
all 45 Kimi proof bodies and 30 ordinary statements. The role ledger
retains 46 proof and 30 statement attempts. Codex supplied 15 key
statements and five definitions.

Both principal span equalities hold for the specified coset basis,
including arbitrary assignments of integral rows. Identification
with the coherent basis remains open. The differential formula
assumes the given realization, the Levi law, a local factorization,
continuity and the specified derivative limits. The fixed-radius
bound needs a common finite-dimensional approximation on the entire
cone. Construction of the actual models and the remaining analytic
estimates are separate tasks.

K859A, K859B and K859C cover [ambient right types](joseph/coset-types.md),
[the operator law](parabolic/evaluation-law.md) and
[the dyadic alternative](lifts/dyadic-test.md) at
`5f2dd67ec57651574a5f38260863e707f2d1db0e` for [#866](https://github.com/jiajunma/unipotentrepn/issues/866),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Job 4941942 passed the root build, strict coverage, the audit of 164,573
declarations in 17,594 modules, Reader with 66,649 distinct names in
759 chapters and the downstream test. Job 4942422 compared the frozen
inputs with the integrated sources. All 67 targets passed fresh replay
with only the permitted axioms. The replay checks type hashes without
separate statement specifications.

Controller 4941440 preserved the preceding 84 nodes from 4940735 and
4940915. Job 4941866 checked all 147 nodes and compared the parent
sources. Job 4942363 matched all 60 original Kimi proofs and 37 ordinary
statements. The ledger retains 64 proof and 38 statement attempts.
Codex supplied 23 key statements and seven definitions.

For the coset basis the right character and multiplicities scale by
the number of copies. The two-witness order and its sign reversal
transfer along this comparison. Identifying the geometric basis
remains open. On section values the normalized operators satisfy
the group law. Extension to the whole source needs surjectivity
of evaluation or the stated descent hypotheses. The weak cycle
formula remains open. The dyadic alternative assumes estimates at
every fixed radius. Excluding the normalized witnesses requires
further analytic input.

K858A and K858B cover [the projection test](lifts/compact-test.md)
and [coset paths](joseph/coset-basis.md) at
`4e5bd7799462eab7a78943d4a7fb46183b9da5ad` for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
and [#865](https://github.com/jiajunma/unipotentrepn/issues/865).
Job 4941506 passed the root build, strict coverage, the audit of
164,486 declarations in 17,531 modules, Reader with 66,582 distinct
names in 756 chapters and the downstream test. Job 4942278
compared the frozen inputs with the integrated sources. All
50 targets passed fresh replay with only the permitted axioms.
The independent replay records type hashes without separate
statement specifications.

Controllers 4940735 and 4940915 supplied this scope. Job 4941083
checked all 84 nodes and matched the preceding 36 modules with
the integrated tree. Job 4942205 matched all 47 original Kimi proof
bodies and 27 ordinary statements. The role ledger records 50
proof attempts and 29 statement attempts. Codex supplied 20 key
statements and three definitions.

After four failures on UFTestHeight, the third delivery from
4940786 was accepted using SHEAF's reviewed local resolution
of the old division lemma name to `div_le_div_iff₀`. The local
notation after the import was the only change. The theorem
statement and proof body are identical. Isolated check 4940829,
read-only SHEAF check 4940866 and controller 4940915 agreed.
The four original attempts remain in the count.

For the compact test the action is already unitary and irreducible
and the bounded linear operator is a nonzero contraction. This gives
a norm and a translation bound. Integration in #808 and the polynomial
estimate in #809 remain open. For Counting the left and product
paths lift between arbitrary copies. The comparison with coherent
continuation still needs the geometric basis.

K857A and K857B cover [coset coordinates](joseph/coset-basis.md)
and [inversion on sections](ac/compact-inverse.md) at
`78457b51e17f1e6091141af3622e3c5a93619f0e` for [#865](https://github.com/jiajunma/unipotentrepn/issues/865)
and [#689](https://github.com/jiajunma/unipotentrepn/issues/689).
Job 4940924 passed the root build, strict coverage, audit of
164,422 declarations in 17,483 modules, Reader with 66,532 distinct
names in 754 chapters and the downstream test. Job 4941887
compared the frozen inputs with the integrated sources.
All 41 targets passed fresh replay with only the permitted
axioms. No separate statement specifications were supplied.

SHEAF 4940735 finished the two independent groups before stopping
on a division lemma in the projection test. Job 4940843 audited
this closed set of dependencies and the corresponding Kimi receipts.
Job 4941562 matched all 34 original Kimi proofs and 20 ordinary
statements. The ledger contains 39 proof and 21 statement attempts.
Codex supplied 14 key statements and seven definitions.

For Counting, arbitrary coset coordinates give the translated
basis and all the right blocks. Left and product reachability,
principal spans and the coherent comparison remain separate.
For A-9.5, inversion on the given normalized sections gives
the left convention, a faithful restriction, the overlap law
and the comparison of compact orbit spans. Surjectivity, the
differentiated action and the full cycle formula remain open.

K856A and K856B cover [principal spans](joseph/principal.md)
and [complementary ascent collections](joseph/descents.md) at
`4f4c5a5fd852ccbcb74fecbff42891d0ce7c75ce` for [#863](https://github.com/jiajunma/unipotentrepn/issues/863)
and [#864](https://github.com/jiajunma/unipotentrepn/issues/864).
Job 4940833 passed the root build, strict coverage, the audit of
164,369 declarations in 17,447 modules, Reader with 66,491 distinct
names in 752 chapters and the downstream test. Job 4941052
matched the frozen inputs with the integrated sources. All 57
targets passed fresh replay with only the allowed axioms. Types
are recorded by hash without independent statement specifications.

SHEAF controller 4940145 completed the dependency closure.
Job 4940697 audited the 195 modules of that run, compared the
parents against the preceding source tree and exported these
54 modules. Job 4940942 matched all 52 original Kimi proof
bodies and 37 Kimi statements. Codex supplied the 15 key
statements and five definitions. Kimi used 53 proof attempts
and 37 statement attempts. The transport failure in job
4940114 produced no translation and took no attempt.

In the regular model, reverse inclusion of the principal spans
realizes the preorder of C-3.20. The quotient is determined by
equality of spans. Signed transport complements the ascent
collections and identifies the target cell once one specifies
a transported occurring label. Identification of the coherent
continuation basis, comparison with the geometric operators
and separation by the collection alone remain open.

K855A and K855B cover [regular support](joseph/support.md) and
[augmentation lines](ac/good-pairs.md) at
`4f65fc10d256b51c1326c8e8a346932e2ada32f5` for [#862](https://github.com/jiajunma/unipotentrepn/issues/862)
and [#852](https://github.com/jiajunma/unipotentrepn/issues/852).
Job 4940628 passed the root build, strict coverage, the audit of
164,306 declarations in 17,393 modules, Reader with 66,434 distinct names
in 750 chapters and the downstream test. Job 4940845 compared the
frozen inputs with the integrated sources. All 86 targets passed
fresh replay with only the allowed axioms. The ledger records
type hashes without separate statement specifications.

SHEAF checked the first group in 4939842 and both groups in
4940145. Slurm lost submission replies in 4940029 and 4940075.
The successor controllers adopted the pending requests, including
the original jobs 4940068 and 4940132. Jobs 4940020, 4940692
and 4940697 checked the selected dependencies, submission history,
Kimi receipts and axiom lists. Job 4940745 matched all 79 Kimi
proof bodies. Four line proofs used a reviewed local transparency
attribute and the original delivery after four attempts.
Kimi wrote 49 ordinary statements. Codex supplied the other
30 key statements and seven definitions.

For a finite group each irreducible right type occurs on just one
regular double cell, with its full dimension as multiplicity.
Its special member and identification in the ambient group are
further steps. At the augmentation ideal the line classification
on the sector quotient requires commuting compact image for
each member. Identification of the paper ideal, characters in
specific groups and positive forms remain separate.

K854A and K854B cover [the Coxeter identification](joseph/transport.md)
and [the bijection on all resolution labels](joseph/labels.md) at
`0a26bc8cc7c9ed9acc6d22c0a44c376b940dbabb` for
[#860](https://github.com/jiajunma/unipotentrepn/issues/860) and
[#861](https://github.com/jiajunma/unipotentrepn/issues/861).
Job 4939996 passed the root build, strict coverage, the audit of
164,209 declarations in 17,311 modules, Reader with 66,348 distinct names
in 748 chapters and the downstream test. Job 4940640 compared the
frozen inputs with the integrated sources. All 59 targets passed
fresh replay with only the allowed axioms. The ledger records the
type hashes without separate statement specifications.

The two groups of targets and their dependencies were verified
in SHEAF job 4939842. The separate line and support calculations
are outside this batch. Job 4940019 checked the selected source
hashes, scope, Slurm records, Kimi receipts and axiom
lists. Job 4940148 matched all 57 Kimi proofs to the submitted
bodies. Kimi wrote 31 ordinary statements, and Codex supplied 26
key statements and two definitions.

For finite Coxeter systems with identified simple generators,
the signed map matches all occurring labels, preserves their
multiplicities and reverses the order given by occurrence and
paths. The ambient and geometric comparisons, complementary
collections and the separation of the special members are
further steps of C-3.21 and C-3.38.

K853A through K853C cover [the right components](joseph/cell-quotient.md),
[their constituents](joseph/constituents.md) and the first part of the
[augmentation packet](ac/augmentation.md) at
`a3298227250dbbd993bba64d32d2dc7269c7453d` for
[#857](https://github.com/jiajunma/unipotentrepn/issues/857),
[#858](https://github.com/jiajunma/unipotentrepn/issues/858) and
[#852](https://github.com/jiajunma/unipotentrepn/issues/852).
The integrated sources in job 4939285 passed the root build, strict
coverage, audit of 164,148 declarations in 17,252 modules, Reader
with 66,289 distinct names in 746 chapters and the downstream test.
Job 4939498 compared the frozen inputs with these sources.
All 122 targets passed fresh replay with only the allowed axioms.
The ledger has type hashes and no separate statement specifications.
Job 4939426 matched 101 Kimi proofs to their submitted bodies. Two
files, AugmentFactor and AugmentBound, have local reducibility
attributes before the statement. Kimi supplied 76 ordinary statements
and Codex supplied 25 key statements.

For finite Coxeter systems the right character of the translated
component is the sign times the original character. This identifies
the multiplicities and reverses the relation witnessed by occurrences
on reachable double cells. Matching the geometric and ambient cells
of C-3.21 and C-3.38 remains open.

For a fixed compact cover and sector, membership at the augmentation
ideal is equivalent to zero Lie action, finite dimension, compact
simplicity and the given full kernel action. Commutation on the image
gives a scalar character. The construction and classification of the
corresponding lines, the identification of the ideal in the application
and unitarity require further work.

K852A and K852B cover [signed inversion](joseph/inversion.md) and
[the two regular bases](joseph/double-cells.md) at
`c7d6fa0a9dba3ab5f1fc804a9875cbc11cb020df` for
[#855](https://github.com/jiajunma/unipotentrepn/issues/855) and
[#856](https://github.com/jiajunma/unipotentrepn/issues/856).
Job 4935838 checked the original proof sources. Job 4939259 built
and audited all 17,145 modules after integration, with 163,997
declarations. Reader checked 66,167 distinct names in 743 chapters.
Job 4939248 compared the frozen inputs with the integrated sources.
All 117 targets agree. Fresh replay used only the allowed axioms.
The records include type hashes and no separate statement specifications.
Job 4939247 matched all 102 Kimi proof bodies to the source. Kimi supplied
88 ordinary statements and Codex supplied 14 key statements.

For finite Coxeter systems the signed Laurent identity specializes
to the duality of the canonical and signed columns. The inverse
transpose formula for the two regular actions shows that longest
multiplication reverses two-sided reachability and induces an
involution of double cells. This proves the order calculation in H11.
The identification of constituents on the quotients and the comparison
with projectives in H10 require further arguments.

K851A and K851B cover [the product and trace](joseph/product.md)
and [the canonical basis](joseph/canonical.md) at
`d33b69c411417e1891f4bfb5ee5bed48dc13a77d` for
[#853](https://github.com/jiajunma/unipotentrepn/issues/853) and
[#854](https://github.com/jiajunma/unipotentrepn/issues/854).
Job 4935478 built and audited the proof sources. Job 4935720 checked
the combined root with 163,851 declarations in 17,040 modules. Reader
checked 66,050 distinct names in 741 chapters. Jobs 4935684 and
4935691 compared the same 147 fresh targets before and after the
merge. All records agree and use only the allowed axioms. There are
no separate replay statement specifications. Job 4935692 compared
all 136 Kimi proof bodies with their sources. Two files add a scoped
Classical opening outside the proof. Kimi supplied 105 ordinary
statements and Codex supplied 31 key statements.

For an arbitrary Coxeter system the regular module has the unital
associative product, involutions and standard trace of H1. The unique
bar-fixed triangular columns form a basis and satisfy both simple
multiplication rules (H), including empty corrections. These results
use finite lower intervals. The signed inversion argument for a finite
system and the comparison with the projective basis and its cells
are separate tasks.

K850A covers [the zero-dimensional seed](ac/seed.md) at
`d3d4bb311439619b958125ae7e16f319efb515e2` for
[the full compact action](https://github.com/jiajunma/unipotentrepn/issues/851).
Job 4935013 built and audited the proof sources. Job 4935360 checked the
combined root with 163,682 declarations in 16,901 modules. Reader checked
65,903 distinct names in 739 chapters. Jobs 4935159 and 4935362 compared
the same 63 fresh targets before and after integration. The records agree,
use only the allowed axioms and have no separate statement specifications.
Job 4935167 matched 54 Kimi proofs and their unchanged files. Kimi supplied
40 ordinary statements and Codex supplied 14 key statements.

Every simple pair on the zero-dimensional space is a labelled line and
is automatically admissible and finitely generated. At the zero ideal the
sector determines the class. The ordinary covers have one class and the
odd metaplectic covers have two, with one in the genuine sector. Other
ideals have no class. The proof uses the full cover on the algebraic
pair. For a positive-dimensional space the zero-orbit component
calculation in [PG2](ac/good-pairs.md#pg2-the-two-base-tests-on-arbitrary-pairs)
remains separate, as do the invariant form and its realization on the
specified real group. A-2.1, A-2.4 and A-3.16 retain their open inputs.

K849A through K849C cover [the two regular actions](https://github.com/jiajunma/unipotentrepn/issues/847),
[the longest element](https://github.com/jiajunma/unipotentrepn/issues/849) and
[the Coxeter and polynomial libraries](https://github.com/jiajunma/unipotentrepn/issues/846)
at `7c4474af3cdf4e606508703fe66cf2236f4a2b80`. Job 4934943 built and audited the root. Job 4935160 checked the
integration with K848, including 163,606 declarations and 120,627 theorems in
16,844 modules. Reader checked 65,840 distinct names in 738 chapters.
Jobs 4935133 and 4935220 compared the same fresh replays before and after
integration. All 597 selected targets matched. The interval order is a
registered instance and the twelve projection checks matched their parents.
Only the allowed axioms occur. No separate statement specifications are
attached to this batch.

* K849A proves the equivalence of the strong orders, finite longest element
  reversal, the normalized left and right actions and the semilinear bar.
  Under a group isomorphism matching simple systems, the actions and the
  two polynomial families transport. The geometric identification, the
  Jantzen comparison in C-3.7 and the categorical implications in C-3.21
  and C-3.38 remain open. The bar-fixed basis is tracked in #854.
* K849B covers the [OpenAI implementation](../../CombUnipotent/KazhdanLusztig/README.md)
  of strong exchange, the regular matrices and the polynomial normalization.
  K849C covers the [Tau Ceti implementation](../../CombUnipotent/TauCeti/README.md)
  of parabolics, strong order and longest element duality. The source
  manifests and licenses accompany the local ports. These proofs retain
  their upstream attribution.
* Job 4935146 matched all 65 new Kimi proof bodies. Kimi supplied 41
  ordinary statements and Codex 24 key statements. Twelve files have
  adjustments outside the proof bodies.

K848A covers [tests on the linear factors](https://github.com/jiajunma/unipotentrepn/issues/841)
and the generic rank formula for the covariant lattice at `abeb0e3abb2a935e6447baa6bb99cb2280f45180`.
Job 4934650 built the root and checked coverage. Job 4934995 checked
the same library with the two new chapters, including 162,501 declarations
and 119,658 theorems in 16,764 modules. Reader checked 65,243 distinct
names in 736 chapters. The fresh replay matched all 71 owner environments
and all 88 declarations. Job 4934935 compared the frozen project with the
current sources. Only the allowed axioms occur. There are no separate
statement specifications in this batch.

* In A-9.5 the stable covariant lattice now carries the generic layer sum
  at each specified principal prime. Its comparison with the filtration
  on the actual induced pair remains open.
* In A-2.3, C-2.20 and C-9.5 the ordered expression has a finite exponential
  expansion near every sufficiently deep path point. The full differential
  test has a common multiplier, nonzero for opposite residues. Establishing
  the character identity and residual estimates remains open.
* Job 4934951 matched all 68 proof bodies to Kimi. Kimi supplied 54
  ordinary statements and Codex 14 key statements. The source comparison
  includes one change outside the proof body in the lattice module.

K847A through K847D cover [signed strata and ordered traces](https://github.com/jiajunma/unipotentrepn/issues/841)
at `0c81861abb6e16e234af0ad18639d0c4ff0a78ee`. Job 4932402 built and audited the root. Job 4934194
checked the same library with five new chapters, totaling 162,375 declarations,
119,552 theorems and 16,693 modules. Reader checked 65,155 distinct
names in 734 chapters. Job 4934292 checked the library export. Jobs 4934195
and 4934301 checked the routes and tooling with the template pinned at this
revision. The four fresh replays matched the project and used only the
allowed axioms. This batch has no separate statement specifications.

* K847A and K847B give signed orbit charts and read generic component
  ranks on principal primes. The coefficient calculation requires a finite
  lattice with the stated actions and local coefficient rule. The application
  to the concrete covariant lattice in A-9.5 remains open.
* K847C and K847D separate ordered traces along a quadratic path and
  assemble the linear blocks and equivalence classes. The actual character
  expansion and the passage from these tests to the induced modules
  of A-2.3, C-2.20 and C-9.5 remain open.
* Job 4934308 matched all 279 Kimi proof bodies. Kimi supplied 180 ordinary
  statements and Codex 99 key statements. The source comparisons include
  adjustments outside proof bodies in 18 modules.

K846A through K846D cover [finite trace and signed block tests](https://github.com/jiajunma/unipotentrepn/issues/841)
at `f3d929c7494d2b81f7a8d22dc0f38bbbb2390544`. Job 4931520 built and audited the root. Job 4931639
checked the same Lean sources with the four new chapters. The audit
counted 161,978 declarations, including 119,212 theorems in 16,402 modules.
Reader checked 64,819 distinct names in 729 chapters. Job 4931704 checked
the library export. Jobs 4931640, 4931709 and 4931714 checked the written
routes, tools and integration with the C-6.14 and C-9.5 updates. The four
fresh replays matched the project and used only the allowed axioms. This
batch has no separate statement specifications.

* K846A proves sign orthogonality on every finite cube and extracts
  repeated weights by linear tests. The induction criterion needs
  a trace expansion, nonvanishing weights, incompatible sign supports
  and independence of the residual tests.
* K846B proves separation on arbitrary nonzero finite windows of
  inequivalent simple pairs. The joint algebra prescribes the action
  on all the chosen bases at once and retains the full compact group.
* K846C orders the operators by covariance. Convergence to the compressed
  traces, or the corresponding diagonal coefficients, suffices for
  residual independence. The simultaneous analytic approximation for
  the actual models remains to be constructed.
* K846D recovers the signed block multiplicities from the doubled
  absolute strings, including repeated and zero entries. The criterion
  uses a common leading exponent, a matching of the signed positions
  and positive multiplicities times a common nonzero scalar in each
  column. The actual expansion, sector and support comparisons, rank
  bounds and count remain open.
* Job 4931717 matched all 141 Kimi proof bodies without edits. Kimi
  supplied 101 ordinary statements and Codex supplied 40 key statements.
  Integration clarified the linear independence comment and used the
  common classical equality decision in the four spectrum applications.

K845A through K845D cover the [signed chart and induction matrix](https://github.com/jiajunma/unipotentrepn/issues/841)
at `c89b0079a75033b6dee059afec8eb4ea44064e5b`. Job 4931296 built and audited the root. Job 4931382
checked the same Lean sources with the revised blueprint. The audit counted
161,781 declarations, including 119,035 theorems in 16,255 modules. Reader
checked 64,658 distinct names in 725 chapters. Job 4931417 checked the
library export. Job 4931422 checked the written routes, tools and links.
All four fresh replays matched the project and used only the allowed
axioms. This batch has no separate statement specifications.

* K845A compares the Witt frame with the original unitary signature and
  transports bases on global special layers to the signed coefficient rule
  in the specified good range of A-9.5. The comparison to the actual
  induced pair and existence of the indicated bases remain open.
* K845B descends a generalized central character and the compact scalars
  through actual simultaneous filtrations. The geometric classification
  uses a unique maximal ideal, the ambient PBW bound, a finite real label
  family, additive detecting ranks with the specified indicator formula,
  invariance on simple pairs and the wall count.
* K845C proves the multiplicity matrix criterion for overlapping columns.
  Independence and the sector count imply spanning. Shared constituents
  must have equal column supports, and the nonnegative integral ranks
  must detect each simple and give nonempty columns bounded by one.
* K845D treats disjoint supports and passes to intrinsic columns, retaining
  the full compact action. The hypotheses of these criteria still have
  to be proved on the actual inductions. The written trace argument also
  tracks the two flag components when the last good plane is retained.
* Job 4931427 matched all 173 Kimi proofs, with one elaboration edit in
  `chart_layer_signed` splitting the same application into two local steps.
  The chart statements use explicit scalar instances and a named basis
  condition. Kimi supplied 105 ordinary statements and Codex supplied
  68 selected statements. The corrected `column_index` statement has a
  separate proof goal from the rejected version. Both remain in the
  role history.

K844A through K844D cover the [unitary Levi, finite sectors and annihilator comparison](https://github.com/jiajunma/unipotentrepn/issues/841)
at `43c01179c7809fd21b8acf55d54cd2bcfb93aa76`. Job 4931137 built and audited the root. Job 4931209
rechecked the same Lean sources with three new chapters. The audit counted
161,564 declarations, including 118,831 theorems in 16,078 modules.
Reader checked 64,472 names in 721 chapters. Job 4931258 checked the library
export. The merged written routes and tests passed in 4931266 and 4931269.
All four fresh replays matched the project and used only the allowed axioms.
This batch has no separate statement specifications.

* K844A solves the block isometry and phase equations, including both
  sheets at zero residual dimension. The concrete parabolic action and
  normalized induction remain to be compared.
* K844B proves the power basis and specialization formulas for an individual
  polynomial row. The geometric comparison for the family is still open.
* K844C recovers the coatom as the annihilator of every simple factor
  under central, sector and PBW support conditions and uniqueness over
  the character. The shifted classification also needs actual series,
  additive ranks, the indicator calculation, positive detection,
  invariance under pair isomorphism and the list bound.
* K844D compares the list bound with finite packet cardinalities and
  simple labels. An estimate on the actual coherent block is still needed
  for [#568](https://github.com/jiajunma/unipotentrepn/issues/568).
* Job 4931279 matched all 118 Kimi proof bodies without edits. Kimi supplied
  88 ordinary statements and Codex supplied 30 selected statements.

K843A through K843D cover [SHEAF work on the Hermitian packet and graded rows](https://github.com/jiajunma/unipotentrepn/issues/841)
at `b8371c7c7b7bd46b9b141f267fa435b04e927dea`. Job 4930845 checked the root and coverage. Job 4930921 checked
the same Lean files with the two new chapters. The audit counted 161,401
declarations in 15,958 modules. Reader checked 64,338 names in 718 chapters.
Job 4931021 verified the library export. The merged routes and tests passed
in 4931041 and 4931042. All four fresh replays matched the project, with
only the three allowed axioms. The batch has no separate statement
specifications.

* K843A and K843B use actual finite composition series of pairs, including
  the full compact action. Coefficients count repeated factors. The
  finite list bound controls the quotient by pair isomorphism.
* K843C counts the shifted paintings and proves the support partition on
  the signed orbits. Its classification requires actual induced pairs,
  packet membership of the constituents, the stated formula for the sum
  of their ranks, positive detection, invariance under pair equivalence
  and the list bound. The packet and positive form applications remain
  open in [#568](https://github.com/jiajunma/unipotentrepn/issues/568).
* K843D treats a single graded row. The polynomial family recovers the
  residual length and sign, including length zero. It does not establish
  the comparison for an arbitrary collection of rows.
* Job 4931070 checked 151 Kimi proofs, 114 ordinary Kimi statements and
  37 selected Codex statements. One reply to the statement request for
  `mixed_source` supplied no translation and counts as invalid. Integration
  added a missing import for `SeriesPairSingleton`. All proof bodies
  match the recorded candidates.

K842A through K842D cover the [next SHEAF proof batch](https://github.com/jiajunma/unipotentrepn/issues/841)
at \`b5ac790100b99d909398741d45ba6052e3fe08f5\`. Job 4930582 built the root,
checked coverage and audited 161,202 declarations in 15,805 modules.
The same Lean sources and pins passed the audit with both new chapters
in 4930658. Reader checked 64,173 names in 716 chapters. Jobs 4930659
and 4930716 checked the paper routes and the library export. The four
fresh results matched the project after replay. All 185 targets use only
the allowed axioms. No independent statement specifications were supplied.

* K842A gives the finite-list argument on actual subpairs and quotients
  with the full compact action. K842B uses the orbit ranks of filtered
  modules on the classical matrix spaces. Its classification still needs
  the core containment and geometric estimates, finite length, the ideal
  and sector actions, the indicator identities and a list bound. This
  does not provide the Hermitian unitary cycle comparison in
  [#568](https://github.com/jiajunma/unipotentrepn/issues/568).
* K842C compares the two specializations through the translated image.
  K842D computes ranks on a common open, including zero ranks. The
  application in [#793](https://github.com/jiajunma/unipotentrepn/issues/793)
  still needs the chosen chart to meet the open and the reduced section
  comparison in the positive case.
* Job 4930726 checked the author records. Kimi supplied all 177 proofs
  and 144 ordinary statements. Codex supplied the definitions and 33
  selected statements. Integration added a basis import, trimmed trailing
  whitespace and specified identity homomorphisms in two linear map
  applications. The attribution hashes refer to the integrated sources.

K841A through K841D cover the [first SHEAF proof batch](https://github.com/jiajunma/unipotentrepn/issues/841)
at `55ccd27695bda5ad1decf0670e69bfb0297b5d19`. The Lean sources and pins
match the full check in 4930088. Job 4930196 checked the same library
with the six new chapters and the extension of the signed lattice chapter.
Its import and axiom audit covers 160,993 declarations in 15,625 modules.
Reader checked 63,988 names in 714 chapters. Jobs 4930307, 4930319 and
4930338 checked the paper routes, the library export and the integrated
tooling. The four replay workers used separate frozen projects. Each
result matched the source after completion. All 375 module replays were
fresh. The 398 named checks include 364 theorems, two instances and two
projections. There are no separate statement specifications in this batch.
The axiom lists use only `propext`, `Classical.choice` and `Quot.sound`.
The [translation record](../../../sheaf/PRODUCTION.md) separates interface
and proof work.

* K841A covers orthogonal packet descent and the wall multiplicity calculation.
  The construction and reconstruction of members and the identification of
  the actual continuation system remain open.
* K841B covers regularity of the lattice, the conditional signed coefficient
  calculation and both central summands. The bases over the orbit section
  and the comparison with the geometric ranks remain inputs.
* K841C covers detection of nonzero subquotients and injectivity under the
  indicated central, dimension, orbit and rank hypotheses.
* K841D covers the positive radical quotient and transfer to the full lift.
  The correspondence theorem, occurrence and nonvanishing at the chosen
  row, the invariant pairing, the cycle comparison and unitary realization
  are separate questions. The [paper entries](entries.tsv) retain the
  conditional status of all six applications.

M438A through M438H repeat verification after the toolchain change in
[#840](https://github.com/jiajunma/unipotentrepn/issues/840). The
[scope and compatibility notes](../../../sheaf/migration/mathlib438.md)
give the exact pin, the comparison with the frozen inventory, and the
separate checks for names outside the replay tool's syntax. Each new
row follows the checked source commit `98e3124a5fa7dae42418ee20f98d6c86c72425f8`.
The 89,448 distinct targets in 15,239 owner modules include
47 independent statement specifications,
8,956 projection checks and 675
registered instances. The worker receipts match the checked inputs.
Every module replay was fresh. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. The full import and axiom audit
covers a larger set than these named replay targets. Neither operation
discharges hypotheses or changes the status of a paper claim. Earlier
batches retain their historical revisions and pins.

M830C and M830U cover the retirement of the aggregate input class in
[#830](https://github.com/jiajunma/unipotentrepn/issues/830). The
[register](../../../sheaf/migration/inputs.tsv) follows all 49 former
fields. The Duflo and Rallis deductions now use the specified matrix
presentations and actual flags. Three unused projections disappeared.
The other 44 entries are conditional. The [domains](../../CombUnipotent/LocalData.lean)
separate the hypotheses for the chosen applications. In particular the
unitarity and counting statements still need mathematical inputs. The
absence of a field path does not establish a statement on the paper objects.

On Lean 4.37.1 job 4926327 built all 15,250 modules, audited the declarations
and checked the reader and the root test. Job 4926869 checked the pending
list, the registrations and the independent specifications. Jobs 4926958
and 4926959 checked the application probes and prepared the frozen sources,
respectively. Both final receipts match the sources. None of the 5,196
replayed modules used a replay cache hit. The 25,355 distinct targets
include 25 statement comparisons, 2,605 projection checks and 116 instance
checks. The axiom lists use only `propext`, `Classical.choice` and
`Quot.sound`. The subsequent paper and DAG integration changed no Lean
inputs. Job 4928017 repeated the project and blueprint index checks on the
integrated tree. This batch does not certify later toolchain revisions.

ACRK1 checks all twelve new declarations. Jobs 4910073 and 4910209
checked the pending list before and after integrating the independent
Laurent kernel work. No earlier record was used for these names.
SHEAF job 4909907 compiled the final sources. The field search from all
twelve roots found no `LocalAssumptions` projection. Traversing the types
and bodies reached 834 project declarations without a registration or
Schmid–Vilonen input. The fresh replays had no cache hits and the live
sources matched the frozen inputs. Job 4910224 checked the import
projection (5,935 modules, 91,489 declarations) and the twelve new
blueprint references. Ten accepted lemma statements have Kimi self-check
receipts. Kimi supplied eleven final proofs at `af99575eaa`. One required
adding the quotient-of-products import. The proof of
[`ranked_direct_sum`](../../CombUnipotent/AC/ReesRankSum.lean) was
completed by GPT after four Kimi attempts. The [proof ledger](ac_authors.tsv)
keeps both clients. The calculation requires a common table and individual
rank readings. It does not supply the signed geometric multiplicities.

RS45 reviews the two-axis chain for [#336](https://github.com/jiajunma/unipotentrepn/issues/336).
Jobs 4909503 and 4909543 compared the import closures and replay records
for 450 distinct declarations from the RS batches through RS44 and ACPI8.
345 records remained valid, including three from RS15SYNC. The other 105
were replayed together with the 20 additions. Jobs 4909690 and 4909694
confirmed reuse of all 200 declarations in OA1–OA10. In particular
[closed injectivity within a stable domain](../../CombUnipotent/AC/OrbitWithinClosed.lean)
and the [universe-polymorphic comparison](../../CombUnipotent/AC/ReesAdmissibleFamily.lean)
apply before taking any ranks. The support comparison only requires the
finite embedded graded family with its stated operator laws. The
filtration comparison also uses the Laurent identification.

Job 4908975 checked the new sources and examined types and proof bodies
from all 670 roots. Among 6,281 project declarations reached, the scan
found no reference to the local assumption class, the SV and wavefront
inputs or the character registrations. The separate field-path check on
386 RS, ACPI8 and new theorems returned no paths.
Job 4909754 checked the dependency projection of 6,147 modules including
its temporary root, 92,417 declarations and 64,257 theorems. The scoped
Reader check inspected 6,920 labels and all 20 new references. Static
root coverage reached 13,760 of 13,760 modules. [A-9.5](ac/induction-proof.md)
remains conditional on the normalized compact realization, the signed
geometric ranks, the cover comparison and their application.

R121–R124 cover the 45 new example theorems in six modules. Filtering
the combined example manifest at 6e77ab68 leaves no pending targets.
Retain these checks while their reviewed sources and dependencies match.
The initial eight batches contain 748 distinct declarations, including 20
matched statement specifications. The four projections are
`LocalData.siegel`, `LocalData.globalizations`, `LocalAssumptions.rallis`
and `LocalAssumptions.smoothVectors`. A successful replay establishes the
Lean declaration with its binders. It does not discharge an input model or
certify that a paper statement has the same hypotheses.

### Associated cycles in [#16](https://github.com/jiajunma/unipotentrepn/issues/16)

AC4 proves `tangent_criterion` in both directions for smooth complex affine charts. The proof includes the empty fibre. The converse uses only finite type of the source algebra and formal smoothness of the reduced fibre. `tangent_on_cover` proves the criterion for every finite principal cover. This resolves [#54](https://github.com/jiajunma/unipotentrepn/issues/54). The direct proof of 8.10 using polynomial vector fields is independent of this result.

AC5 uses the [string shift](../../CombUnipotent/Orbit/StringShift.lean) on a line or a hyperbolic multiplicity plane. It reduces the individual specializations in [#52](https://github.com/jiajunma/unipotentrepn/issues/52) to finding the skew perturbations and checking their end vectors. Strict coverage on the AC5 tree reached 7914 of 7914 modules. AC4 and AC5 used the same worker with separate fresh requests. The earlier development diagnostics were corrected before the two recorded checks. Receipt jobs 4884201 and 4884202 both completed with exit code zero.

AC6 constructs all five [skew lines](../../CombUnipotent/AC/Degenerate.lean). AC7 removes the scoped skew specialization class. The [full closure theorem](../../CombUnipotent/AC/Boundary.lean) uses both form signs and all occurring diagrams. AC7 rechecks the specializations after cleanup of the chain and parity proofs and the affected declarations after removal of the input. Exactly six existing signatures changed, each by removal of the geometric premise. The batch includes the eight declarations of `Homogeneous.Classical` that depend on the comparison. The application to 8.8 concerns only the commutative lift. The [open-set comparison](../../CombUnipotent/AC/Open.lean) uses both actual slice ideals and constructs coordinates on the entire polarization. The higher-layer collapse of 8.13 assumes an orbit table reading.

Independent Lake job 4884428 rebuilt the comparison on 384413ad24, checked both remaining field paths from `Model.regular_bound`, then built the open-set and transfer modules. The two registered projections are `GradedSupport.compare`, used on the two spaces, and `FockLength.finite`. The probe records one path per projection. The two sides were checked in the proof itself. Strict import coverage reached 7979 of 7979 modules on that tree. Neither batch used the optional build delta or reused a kernel replay. Jobs 4884384 and 4884477 checked the AC6 and AC7 receipts.

Full review 4884532 at 384413ad24 built the root and audited all 7979 modules, including 122060 declarations and 85736 theorems. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. The reader checked 40300 distinct declarations and 4432 tags in 525 chapters. The root smoke test passed. The generated index and reader contain `closure_order` and `descends_8_15` and omit the discharged `SkewDegenerations` input.

AC8 constructs the [evaluation isomorphism](../../CombUnipotent/AC/Evaluation.lean) on the actual quotient by the point ideal. It uses [descent of invariant fractions](../../CombUnipotent/Homogeneous/RatioDescent.lean) and transitivity. No section, local freeness or connectedness hypothesis is needed. [The cover coordinates](../../CombUnipotent/AC/Coordinates.lean) are finite generators, separate group elements and realize all complex points. The new 66 declarations include the section-model comparison. The 12 geometric and tangent targets were rechecked after changes to the orbit dependency. The eight open-set declarations were rechecked after simplifying the local algebra instances. All 20 retained their type hashes and axioms. Neither the optional build cache nor a replay cache was used. Job 4884820 verified the receipt. Strict coverage reached 8149 of 8149 modules on the checked tree.

The independent full build of AC8 at `b1a990e207` completed in job 4884710. Audit checked 123769 declarations including 87077 theorems in 8149 modules. Reader checked 41164 declarations and 4492 tags in 527 chapters. The smoke test and the retired-input check passed.

AC9 proves [Joint.exact](../../CombUnipotent/AC/Kernel.lean) using projectability of the subgroup fixing a polarized map. Right-invariant averaging on matrix functions extends to both sheets. The preimage and image of the relation spaces give injectivity, exactness and surjectivity with the prescribed maps. This includes nonsemisimple stabilizer actions. [Joint.SingleValue](../../CombUnipotent/AC/Joint.lean) specifies the separate regularity and uniqueness task in #125. The map on the full groups and comparison with the geometric table remain in #56. Strict coverage at `2f76f5fc77` reached 8246 of 8246 modules. All 35 declarations were new and freshly replayed with unchanged sources, without a build or replay cache hit. Receipt job 4885043 recorded 26 theorems and nine definitions, each with only the standard three axioms.

AC10 proves [Joint.summand](../../CombUnipotent/AC/Summand.lean). The joint group is closed in the product of the covers. Descent along its surjection onto the target stabilizer uses #108 and #109. Transport proves the partner equations for all lifts and identifies the quotients for all incident points. The class is unique and is zero for an empty incidence set. The exactness argument of AC9 and the group relations are used for the next step in #56. Strict coverage at `672e16fd9f` reached 8292 of 8292 modules. All 55 declarations were new. Replay was fresh with unchanged sources and no build cache. Receipt job 4885215 recorded 41 theorems and 14 definitions using at most the three standard axioms.

AC11 proves [Joint.positive_map](../../CombUnipotent/AC/LiftMap.lean), [Model.geometric_map and geometric_upper](../../CombUnipotent/AC/Geometric.lean) for #56. A single homomorphism on the full groups agrees with the table for every rational source and all its ideal layers, including the opposite character. On the matching block the graded comparison uses that homomorphism directly. [Joint.weak and marked](../../CombUnipotent/AC/Marked.lean) give the two comparisons with their distinct hypotheses. #131 concerns the separate equivalence with algebraic bundles. #137 and #138 concern the mixed cycle assignment and the actual commutative lift. Strict coverage at `f314ffc705` reached 8427 of 8427 modules. The declaration list was regenerated after moving `rational_of_algebraic` to FibreMove. The 44 new declarations passed fresh replay on unchanged inputs without a build or replay cache hit. Receipt job 4885382 recorded 35 theorems and nine definitions with just the three standard axioms.

AC12 proves the [two-coefficient criterion](../../CombUnipotent/AC/LocalAction.lean), [additivity and layer formula](../../CombUnipotent/AC/LayerReading.lean), [Lemma 8.13 and good filtration independence](../../CombUnipotent/AC/MixedClass.lean) for #137. The diagonal action on the base change agrees with the quotient action on all pure tensors. No central character hypothesis occurs. Additivity for exact sequences of Harish-Chandra modules is a separate assertion. The comparison with the actual commutative lift is #138. Coverage reached 8525 of 8525 modules. After the tensor comparison was added, the 46 declarations passed fresh replay on unchanged sources. No build or replay cache was used. Receipt job 4885513 recorded 39 theorems and seven definitions with just the standard axioms.

AC13 proves [Propositions 8.12 and 8.16 on the full polarization](../../CombUnipotent/AC/Native.lean), the [two losses](../../CombUnipotent/AC/MixedUpper.lean) and the [comparison for arbitrary filtrations](../../CombUnipotent/AC/Arbitrary.lean) in the ordered stabilizer groups. The [conditional 8.17](../../CombUnipotent/AC/MixedBound.lean) reads both central characters. Of the nine roots inspected in job 4885586, only `Model.full_bound` referenced `GradedSupport.compare` and `FockLength.finite`. Its statement requires the former on both sides and the latter on the specified model. The other eight statements were also checked directly. #156 applies the comparison to the complex bundle groups. Coverage reached all 8627 modules. The replay includes 38 new declarations and four in Geometric and Marked after removing unused scalar hypotheses from `Model.geometric_map`. Only its type changed. Receipt 4885631 recorded 34 theorems and eight definitions on unchanged inputs, with no build or replay cache hit and only the standard axioms.

AC14 identifies the [ordinary fibres](../../CombUnipotent/AC/BundleFibre.lean), [finite sum of layers and base change](../../CombUnipotent/AC/BundleLayers.lean) and [unique transfer](../../CombUnipotent/AC/BundleMap.lean) in the complex orbit bundle groups. [8.12 and 8.16](../../CombUnipotent/AC/BundleComparison.lean) on the full polarization and the [graded kernel identity](../../CombUnipotent/AC/BundleLoss.lean) hold without PBW or length inputs. [8.17](../../CombUnipotent/AC/BundleBound.lean) uses the explicit polynomial model, #49 and #50. Strict coverage found all 8,729 modules. Receipt job 4885803 recorded the 25 theorems and ten definitions, each with only the three standard axioms. After the AC11 library build timed out in job 4885319, job 4885776 completed a full isolated build, audit, reader generation and project test at the AC14 revision. The audit checked 128,929 declarations including 91,060 theorems in 8,729 modules. The reader checked 43,905 distinct declarations. Of the 25 AC14 theorem bodies, only `Bundles.theorem_8_17` reached either `GradedSupport.compare` or `FockLength.finite`, both through `Model.full_bound`. The two unused hypotheses reported in the bundle comparison were removed in AC16.

AC15 gives the [canonical submodule and quotient](../../CombUnipotent/AC/HCQuotient.lean), [both good filtrations](../../CombUnipotent/AC/HCInduced.lean) and [the strict graded sequence](../../CombUnipotent/AC/HCSymbols.lean) of #149. [HC.exact_cycles](../../CombUnipotent/AC/HCExactCycles.lean) is unconditional for any compatible good filtrations with the middle power bound. [Sequence.bounded_cycles](../../CombUnipotent/AC/HCBoundedCycles.lean) applies the comparison of #49 to the three modules. It assumes that input. Strict coverage found all 8,781 modules. Receipt job 4886064 recorded 30 theorems, 12 definitions and two structures with only the three standard axioms. The actual coordinate ring action in Definition 8.1 is #171.

AC16 proves [the tensor condition](../../CombUnipotent/AC/Equivariant.lean), the [coordinate action](../../CombUnipotent/AC/SliceRegular.lean), [all points](../../CombUnipotent/AC/SlicePoints.lean) and [the bounded domain equivalence](../../CombUnipotent/AC/AffineBound.lean) in #171. In addition to the 32 new declarations we replayed six bundle declarations after removing the unused commutation parameter of `Bundles.positive_map` and finite index parameter of `Bundles.comparison`. Only these two types changed. Strict coverage found all 8,834 modules. Job 4886317 recorded 26 theorems and 12 definitions with the three standard axioms. Job 4886262 checked 56 theorem bodies from AC15 and AC16. The paths to `GradedSupport.compare` start at `HC.Sequence.bounded_cycles` and `Bundles.theorem_8_17`. Only the latter uses `FockLength.finite`. An unused tower parameter on `Affine.equivariant_iff` is tracked for the support application in #150.

AC17 proves [the two support tests](../../CombUnipotent/AC/SliceSupport.lean), [shifted polynomial evaluation](../../CombUnipotent/AC/ShiftSymbols.lean), [the trace inclusion](../../CombUnipotent/AC/PBWSymbols.lean) and [HC.power_of_bounded](../../CombUnipotent/AC/PBWPower.lean) for #150. The implication holds without irreducibility, finite length or occurrence. The reverse still needs #151. To keep the implication independent of the applications in 8.5 and 8.17, `Mixed.OnSlice` moved to [SliceAlgebra](../../CombUnipotent/AC/SliceAlgebra.lean). Its representation hash changed, with identical source definition and binder heads. The two compatibility theorems in [SliceEquivariant](../../CombUnipotent/AC/SliceEquivariant.lean) drop the unused scalar tower. We checked the 45 new declarations and 33 declarations affected by this change of import order and hypotheses. Strict coverage found all 8,906 modules. Receipt 4886637 recorded 59 theorems and 19 definitions with only the three standard axioms.

AC18 proves the [PBW union formula](../../CombUnipotent/AC/HCAnnihilator.lean), [finite length induction](../../CombUnipotent/AC/HCComposition.lean) and the [reverse implication](../../CombUnipotent/AC/SupportInduction.lean) conditional on [the irreducible witness](../../CombUnipotent/AC/DenseWitness.lean) in #151. This replaces the earlier assumption of all of 8.2. Strict coverage found all 8,968 modules. Receipt job 4886862 recorded 23 theorems, two definitions and one class with just the three standard axioms. The five repeated declarations have revised types. Field inspection 4886796 on those 23 theorem bodies reached `DenseOrbit.witness` only from `HC.vogan_comparison`, `Model.bounded_of_realizes`, `Model.regular_bound`, `Model.full_bound` and `Bundles.theorem_8_17`. Only the last three reach `FockLength.finite`. In each application the witness is used on the target. [Bounded exact sequences](../../CombUnipotent/AC/HCBoundedCycles.lean) use neither field. The new issues #189–#192 separate the component, primitive orbit, growth and boundary steps in #151. Job 4886878 passed the isolated full build, audit, reader and tests at `24a08c536f`. The audit covered 130894 declarations in all 8968 modules. The reader checked 45036 distinct declarations and 4823 tags in 541 chapters. The published comparison names were present and the old support and skew degeneration inputs were absent.

AC19 proves [nonempty support](../../CombUnipotent/AC/SupportNonempty.lean), the [dimension test](../../CombUnipotent/AC/WitnessDimension.lean) and [separation by component translates](../../CombUnipotent/AC/TranslateKernel.lean). The [finite intersection formula](../../CombUnipotent/AC/TranslateUnion.lean) uses the PBW product estimate and antitonicity. The application to all translates at this stage assumes finiteness. The inequalities in [Issues 190–192](../../CombUnipotent/AC/DimensionInputs.lean) remain separate. Strict coverage found 9058 of 9058 modules. Job 4887556 recorded 26 theorems, 12 definitions and three classes, all new. All nine module replays were fresh and the source comparison was empty. Field inspection 4887491 checked all 26 theorem bodies. Only `DenseOrbit.of_bounds` and `comparison_of_bounds` reach the three new fields. The latter supplies the constructed witness to `HC.vogan_comparison`, which is the only path here to `DenseOrbit.witness`. The contradiction in `dense_of_bounds` takes the three predicates explicitly.

AC20 proves [covariance on the PBW dual](../../CombUnipotent/AC/TwistVariety.lean) and [finiteness of ideal translates](../../CombUnipotent/AC/FiniteTwists.lean). The [Cayley path](../../CombUnipotent/AC/FullArc.lean) uses an auxiliary grading with the defining form unchanged. Scalar tests of an ideal along this path satisfy a [rational system](../../CombUnipotent/AC/RationalSystem.lean) with an arbitrary index set and a finite right hand side. The resulting [component formula](../../CombUnipotent/AC/FiniteTwists.lean) is unconditional for every simple differentiated quotient, including both sheets and the zero algebra. The independent task of finding the top stratum in #190 is open. Strict coverage reached 9323 of 9323 modules. Job 4887798 recorded 40 theorems, nine definitions and one structure, all new. All 13 replays were fresh with unchanged sources. Field inspection 4887756 found no path to `DenseOrbit.witness` in the 40 theorem bodies.

AC21 proves [the layer bound](../../CombUnipotent/AC/HilbertGrowth.lean) in #195 from the equations of the whole support. It proves [linear detection](../../CombUnipotent/AC/LinearDetection.lean) in #196 by reducing commutators to words of length at most four times the product of the PBW degree and the size of the generating family. The [operator bound](../../CombUnipotent/AC/DimensionGrowth.lean) proves #191 with no cyclicity, length, character or orbit premise. Strict coverage reached 9343 of 9343 modules. All 17 kernel replays were fresh with unchanged inputs. Job 4888210 recorded 58 theorems and 19 definitions, including 74 new declarations. The revised use in [WitnessDimension](../../CombUnipotent/AC/WitnessDimension.lean) required rechecking the dimension contradiction and the two applications. Only the types of DenseOrbit.of_bounds and comparison_of_bounds changed. They no longer take a growth input. Field inspection 4888131 checked all 58 theorem bodies. Only those two applications use the maximal stratum and Cartan boundary fields. The last comparison uses the witness supplied by the preceding construction.

AC22 verifies [central characters](../../CombUnipotent/AC/CentralScalars.lean) for every simple module in #203 and [classical reductivity](../../CombUnipotent/AC/ClassicalReductive.lean) in #204. It proves [saturation by the full isometry group](../../CombUnipotent/AC/OrbitMatrices.lean) in #205 and [projection bounds](../../CombUnipotent/AC/DualUnions.lean) for finite ranges in #206. Hence [the top stratum](../../CombUnipotent/AC/TopStratum.lean) in #190 follows from #140. The separate maximal-stratum input is retired. Strict coverage reached 9565 of 9565 modules. All 16 replays were fresh with unchanged sources. Job 4888683 recorded 57 theorems and 9 definitions, including 58 new declarations. Eight checks were repeated for the new dependency of the dense witness and for removing the redundant finite-dimensional premise of Growth.with_third, including its use in the generator and operator estimates. Only the types of that lemma, DenseOrbit.of_bounds and comparison_of_bounds changed. Field inspection 4888581 found the primitive orbit field in top_stratum and both witness applications. Only the two applications used the boundary field. The final comparison uses the dense witness constructed locally. An earlier inspection job 4888567 failed during staging for lack of temporary space and supplies no evidence.

A separate integration check at 3c64f5be75 verified the AC21 snapshot. Job 4888346 passed the full Lean 4.37.1 build (26677 jobs), Audit (133832 declarations, 95113 theorems in 9343 modules), Reader (46745 distinct Lean names, 4977 tags in 547 chapters, 4411 statements) and test.lean.

AC23 verifies the [finite orbit cover](../../CombUnipotent/AC/FinitePieces.lean) in #209 and the [two tangent ranks](../../CombUnipotent/AC/TangentRank.lean) in #210. The [orbit dimension bound](../../CombUnipotent/AC/TestUpper.lean) in #213 and [strict drop](../../CombUnipotent/AC/DimensionDrop.lean) in #214 reduce [the boundary estimate](../../CombUnipotent/AC/CompactRank.lean) in #192 to #211 and #212 for two gradings. Strict coverage reached 9687 of 9687 modules. All 22 module replays were fresh with unchanged sources. Job 4889112 recorded 61 theorems and 18 definitions, including 64 new declarations. Fifteen checks were repeated to remove the redundant finite-dimensional premises of ClassicalOrbit.third and trace_action, qualify the isometry namespace in the saturation proof, and check their uses. Only the two premise changes affected types. Field inspection 4889076 on all 61 theorems found the primitive orbit field in top_stratum and both witness applications and the boundary field in both applications. The comparison uses its local dense witness. None of the 46 new theorems uses these fields. The linter also reported an unused premise on dual_trace.

AC24 proves the [group test bound](../../CombUnipotent/AC/GroupBound.lean) in #211 by finite translated Cayley charts and [the tangent coordinate estimates](../../CombUnipotent/AC/TangentTests.lean) in #212 by explicit curves. The [orbit dimensions, strict drop and strict half dimension](../../CombUnipotent/AC/CartanEstimate.lean) in #213, #214 and #192 are unconditional. The [dense witness and comparison](../../CombUnipotent/AC/WitnessDimension.lean) now use only the primitive orbit assertion for the skew Lie algebra. The Cartan boundary input has been retired. Strict coverage reached 9793 of 9793 modules. Job 4889405 recorded 39 theorems and 7 definitions after fresh replay of all 14 modules without source changes. The 36 new declarations are supplemented by three checks on the changed witness module and seven checks removing the unused dimensional premise on dual_trace and following its uses. Only dual_trace, DenseOrbit.of_bounds and comparison_of_bounds changed type. Field inspection 4889324 found the primitive orbit field in top_stratum and the two witness applications. Only comparison_of_bounds uses the dense witness field, supplied by the local construction. At the ledger revision b61e739425, CPU job 4889561 completed the full build, audit of 136352 declarations including 97322 theorems in all 9793 modules, blueprint reader with 48323 distinct names and 5150 tags in 555 chapters, test file and AC inclusion and retirement checks.

AC25 identifies [the nilpotent ideal](../../CombUnipotent/AC/NilpotentIdeal.lean), transfers its power through the joint space and [keeps the specified weighted levels](../../CombUnipotent/AC/FilteredLift.lean) of #236. The transfer uses the source sheet condition and works for each given compatible filtration. Applying it to every finite length source at that revision used #235. [The component proof](../../CombUnipotent/AC/TraceSupport.lean) reduces that assertion to #249 without #140. Strict coverage reached 9921 of 9921 modules. Job 4890361 recorded all 13 theorems and five definitions after six fresh module replays, with no changed sources and only the standard axioms. Diagnostic job 4890201 built the module and reported empty primitive and dense orbit paths on the 13 theorems. Its last probe exited 1 because the length class is outside these imports. AC26 completes this diagnostic and addresses the four local-instance style warnings in FilteredLift. The uniform constructions for JAMS 8.3 and 8.4 are tracked in #262–264.

AC26 instantiates the [invariant trace construction](../../CombUnipotent/Annihilator/TraceCentral.lean) in the defining representation and computes its [principal terms](../../CombUnipotent/AC/SymbolMatrix.lean) on the actual first layer. The central quotient argument proves #235 and gives [nilpotent support on every compatible filtration of the realization](../../CombUnipotent/AC/NilpotentLift.lean) without assuming a dense orbit or finite length of the target. Strict coverage reached 10039 of 10039 modules. Job 4891030 recorded 27 theorems and 11 definitions from eight fresh replays with unchanged sources and only the standard axioms. Of these, 35 are new. Three recheck the unchanged types and axioms in FilteredLift after correcting the local instance syntax. At the same revision job 4890962 imported Regular explicitly. No field paths to PrimitiveOrbit, DenseOrbit or FockLength occurred at the 37 theorem roots of AC25 and AC26 combined. The source argument uses the central character of a simple differentiated quotient, with no orbit or target length assumption. The remaining compact multiplicity and descending chain steps are #237 and #238, the latter split into #277–279.

AC27 identifies the [rank test for the nilpotent cone](../../CombUnipotent/AC/NilpotentTest.lean) without an occurring partition assumption. Noetherian covariants over a nilpotent thickening and a common cutoff for each test prove [finite compact multiplicity](../../CombUnipotent/AC/NilpotentAdmissible.lean). The proof allows mixed sheets and does not use finite length of the tested module. It supplies [the compact hypothesis](../../CombUnipotent/AC/LiftMultiplicity.lean) of the algebraic criterion for each realization on the full quotient. Job 4891394 recorded 13 theorems and one definition after five fresh kernel replays with unchanged sources and standard axioms. Strict coverage was 10094 of 10094. The remaining step for #50 is to combine this result with HW34 and remove the registered input from its applications.

AC28 combines [AC27](../../CombUnipotent/AC/LiftMultiplicity.lean) and [HW34](../../CombUnipotent/Howe/AlgebraicFull.lean) on the same full quotient. The [algebraic length theorem](../../CombUnipotent/AC/RealizedLength.lean) does not require any orbit or range condition. The target witness of #151 is used for the representation bound in 8.5 and for the regular versions of 8.17. The commutative assertion in 8.8 already follows from the common moment inclusion. The registered FockLength input is retired. Three new declarations and twelve affected declarations were checked because the length input, module dependencies and location of the regular comparison changed. The only type changes are the removal of this input from Model.regular_bound, Model.full_bound and Bundles.theorem_8_17. Strict coverage was 10203 of 10203. Job 4891745 recorded twelve theorems and three definitions with fresh replay, unchanged sources and only standard axioms. The separate analytic quotient in #26 and the identification of the oscillator in #264 do not follow from length.

Independent job 4891696 rebuilt the affected modules on a6edd759bf and inspected 25 theorem bodies from AC27 and AC28. The only paths to `DenseOrbit.witness` are from `Model.lemma_8_5_full`, `Model.regular_bound`, `Model.full_bound` and `Bundles.theorem_8_17`, through `bounded_of_realizes` and `HC.vogan_comparison`. No path reaches `PrimitiveOrbit.irreducible`. In particular neither compact multiplicity nor finite length depends on either witness.

AC30 proves [extension and eventual surjectivity](../../CombUnipotent/AC/TwoDenominators.lean) over a domain with a decomposition monoid, including polynomial rings. The two denominators need only be relatively prime in the sense of divisibility. No finite generation of the later layers is assumed. Application to the saturated layers of a Rees algebra remains in #299. Strict coverage was 10365 of 10365. Job 4891824 recorded nine theorems and two definitions after fresh replay with unchanged inputs and at most the standard axioms. For the [translation records](ac_authors.tsv), GPT supplied the mathematics and fixed statements. Kimi translated four bodies (59 lines) and the Codex takeover produced one (20 lines). The Git checks covered the client trailers, introducing patches and proof hashes. The other four theorems and both definitions were written directly.

AC31 proves [nilpotence of the boundary torsion](../../CombUnipotent/AC/NilpotentTorsion.lean) with a single exponent for the entire ideal. The two-sided prime ring is Noetherian on both sides, the reduction along the central regular parameter is commutative, the grading is nonnegative, and the ideal contains a nonnilpotent element. Finiteness, torsion freeness and the relatively prime scalars are required on the quotient by boundary torsion. The two denominators act after reduction. The specialization to a primitive quotient, the dimension gap and the normalization remain open in #300–303. Strict coverage was 10400 of 10400. Job 4892056 recorded 58 theorems, 23 definitions, three instances and four structures with at most the standard axioms. All 12 modules had fresh kernel replay on unchanged inputs. GPT wrote the mathematical proofs and formal statements for [three translated proofs](ac_authors.tsv) in FiniteDetection. Kimi supplied the three verified bodies (54 lines) at b6e78d34. The Git and proof hash audit included the introducing revisions. The other results were written directly.

AC29 constructs [one polynomial model](../../CombUnipotent/AC/PolynomialModel.lean) for each pair and its two covers before specifying a module, filtration or orbit. It proves finite generation and the weighted comparison under the source sheet condition, and realization and finite length with their precise vacuum and cover hypotheses. The application to the prescribed covers is #263. Identification of the vacuum-generated submodule and its relations is #264. Strict coverage was 10366 of 10366 at dfed523fbd. Job 4892214 recorded 13 theorems and eight definitions after fresh kernel replay with unchanged inputs and only the standard axioms. For the [translated proofs](ac_authors.tsv), GPT wrote the mathematics and fixed statements. Kimi contributed five bodies (51 lines) at 9b7c0f35. The Codex takeover contributed one body (seven lines) at b5c13b64. Both commits passed the Git and proof hash checks. The other seven theorems and the definitions were written directly.

AC32 applies the corrected exponents to the source and target [stage covers](../../CombUnipotent/AC/CompactVacua.lean). The signed kernel lemma allows an arbitrary integer power on a linear group and an odd power on the metaplectic cover. It agrees on classical pairs with the [normalization by the correction character](../../CombUnipotent/Homogeneous/PairVacua.lean). The two moment pullbacks and the local algebraicity criterion give Lemma 8.3 for every full chart, including mixed modules and zero. The good filtration and finite length statements concern the same polynomial quotient. Identification of that quotient with the given oscillator is #264. Strict coverage was 10504 of 10504. Job 4892573 recorded 13 theorems and three definitions after a fresh replay with unchanged inputs and only the standard axioms. The full build, audit, reader and entry-point checks for AC28 at 183f3e4471 completed on job 4891759 with 10203 modules, 139651 declarations, 99946 theorems and 49971 distinct blueprint names.

The integration of TOP4 changed two transitive inputs of AC32, ProjectiveInput and VermaEnd, and removed earlier dependencies. Pending review 4892598 retained eleven declarations in AppliedModel and CompactVacua. AC32R rechecked those eight theorems and three definitions without a replay cache hit. The types and standard axiom sets agree with AC32. Receipt 4892806 records them. ClassicalVacuum has unchanged dependencies and keeps its AC32 evidence.

For AC33 the [first and second projection](../../CombUnipotent/AC/ExactProjection.lean) are surjective morphisms of the pair. Exactness uses intersection and image filtrations. The [class identities](../../CombUnipotent/AC/QuotientLoss.lean) allow any five compatible target filtrations. The [stage theorem](../../CombUnipotent/AC/StageBound.lean) uses the forward implication in 8.2, including for mixed central characters, and proves symbol support. The target annihilator conclusion still requires #151. The given oscillator and the actual analytic projections remain in #264, #342 and #343. Receipt 4892841 records sixteen theorems, ten definitions and two structures with only the standard axioms after fresh replay. The comparison with 213b5503 found no changed inputs. Strict coverage there reached all 10702 modules. Job 4892810 queried the 42 theorem bodies of AC29, AC32 and AC33 at e1b737e069 with both field probes. There was no path to PrimitiveOrbit.irreducible or DenseOrbit.witness. In the statements, the source annihilator bound is an explicit hypothesis and both arrows are supplied as surjective morphisms. In the proof, supported_of_bounded, graded_loss and the two applications of Projection.formula take the forward direction and then compare symbols. The class on the target is measured using the dual vacuum. This check gives no identification of either analytic arrow and no reverse PBW implication.

AC34 proves [codimension two](../../CombUnipotent/AC/CodimensionTwo.lean) on the skew algebra, including the very even case, the zero orbit and empty boundaries. Polynomial tests allow any subset of the proper boundary. Only the untruncated dimension inequality assumes a nonempty subset. This provides the second dimension drop needed by #302. The special fibre, normalization and application to a primitive quotient remain open in #300, #302 and #303. Codex supplied the mathematics and statements. The two [Kimi translations](ac_authors.tsv) in AlternatingRange were checked in jobs 4892727 and 4892741, then replayed in the project with the other eighteen declarations. Receipt 4892960 records fifteen theorems and five definitions with only standard axioms and no replay cache hits. No inputs changed on integration at 5b7a6e86. Strict coverage reached all 10722 modules.

AC35 identifies the real compact and trace generators with those of traceJoint on the union of the smooth filtration given compatible source actions and a full compact image. Under equality of the two relation spaces, [joint_comparison](../../CombUnipotent/AC/TraceFiltration.lean) identifies the actual tensor classes, every weighted level and the commuting polynomial operators. AC39 supplies the equality with the full relation space using compact balance and density. The source module on the real filtration is a separate input in #348. Receipt 4893033 records seven theorems and five definitions after fresh replay with standard axioms. Comparison at 2dc12632 found no changed inputs and strict coverage reached all 10803 modules.

AC36 proves [noetherian_of_fibre](../../CombUnipotent/AC/NoetherianFibre.lean) under explicit grading, regularity and commutative special fibre hypotheses. The same grading constructs the degree data for AC31. The concrete primitive Rees algebra is still required in #300. The first translation job 4892951 yielded no candidate. The retry 4892972 supplied the uniform stabilization lemma, checked in 4892991. See [the proof authors](ac_authors.tsv). Receipt 4893088 records 17 theorems, nine definitions and a structure with only standard axioms, with no cache reuse in the final review. Comparison at 52beac91 found no changed inputs. Strict coverage reached all 10892 modules.

AC38 proves [symbol_cokernel_of_first_homology](../../CombUnipotent/AC/SymbolLocalization.lean) and the formula for the linear isomorphism on fractions over the localized ring. This is a general implication, independent of the representation theory. Identifying the first two relative differentials and proving the required exactness in K4 remain in #364. Receipt 4893599 contains 58 theorems, 32 definitions and six structures with standard axioms and no replay cache hits. All 10970 modules were reachable at this revision. The first translation intake 4893274 found a title mismatch before dispatch. After the checklist correction, the two Kimi attempts in 4893398 failed in Lean in 4893437. Codex repaired the same statements in 4893451 and both passed in 4893479. See [authorship](ac_authors.tsv).

AC37 proves [lemma_8_4_signatures](../../CombUnipotent/AC/NativeSignatures.lean) from the constructed oscillator. The entire complex Lie algebra and the actual compact operators generate the native relations. The finite length action on that quotient is fixed before choosing any good filtration. The weighted levels and equivariant surjection are explicit, including when the quotient is zero. No smooth projection, primitive orbit or local exactness is assumed. Receipt 4893608 records seven theorems and four definitions with only standard axioms and no final cache hits. Fresh comparison at 3e154ba8 found no changed inputs. Strict coverage reached all 11074 modules after integration. Field inspection 4893571 at 5afdd924cd found no path to PrimitiveOrbit.irreducible or DenseOrbit.witness in the seven AC37 theorems. The previous whole-project check 4892811 at e1b737e069 built all 10611 modules and audited 142394 declarations. Its reader failed on a duplicate chart tag, already disambiguated with its concordance reference in 5e8e7225.

AC39 proves [trace_comparison](../../CombUnipotent/AC/TraceRelations.lean). First take compact balance for the polynomial action on the source. The derivative in a compact Lie direction has the source vacuum sign, including the inverse path. Balance and trace directions give every Lie generator. Sheet density gives the remaining equality of relation spaces. For matching trace and compact operators on the union of levels and a full real compact image, AC35 now identifies the full quotient with the joint quotient on tensor generators, each weighted level and all commuting polynomial operators. The compact-finite realization in #348 and the projections in #342 and #343 are separate. Receipt 4893732 records ten theorems with standard axioms. All three final replays were fresh. At 02b93612 the source comparison found no changes and strict coverage reached all 11235 modules.

AC41 proves the missing block criterion for any form adjoint, including a degenerate kernel, then averages in the corrected fixed spaces. A regular target value and a source value in the descended closure suffice for the rank calculation. At excess zero or one this gives the two surjectivity assertions of K1. This result does not assert flatness, Koszul exactness or equality of cycles. Those steps of #364 are still open. Receipt 4893892 records ten theorems and two definitions with standard axioms, no final replay cache hits and no input changes at 2c650830. Strict coverage reached 11289 modules.

AC42 compares the Laurent construction with the natural filtration symbol by symbol, with all integer offsets. The [target trace action](../../CombUnipotent/AC/TensorLevels.lean) on the tensor product precedes all quotients. The relative chain complex in #403, the graded tensor formula in #404 and the local exactness step are separate. Formal Geyser run a2ea024d62c367f9d0d94e7e at b39056e2a9 translated the three finite section lemmas from the reviewed statements and proofs. Jobs 4893876 and 4893896 verified all three Kimi bodies. Their 30 lines and hashes at cd45d34ca5 are recorded in [the attribution file](ac_authors.tsv). Receipt 4893975 records 15 theorems and seven definitions with the standard axioms after four fresh module replays. At 7ad406a3 there were no input changes and strict coverage reached 11313 modules.

AC44 proves the inverse in [every homogeneous degree](../../CombUnipotent/AC/TensorCoefficient.lean), the two signs and every delayed source formula before passing to compact coinvariants. Receipt 4894254 records 24 theorems and eight definitions with the standard axioms, with seven fresh replays. No input changed at 65eee0bf and strict coverage reached 11485 modules. Formal Geyser runs 23d282923f5f53e8eca23d76 and 9d0eed783c580a9109cdb00c at e0bfdfb7 used the reviewed proofs and statements. Jobs 4894069 and 4894075 accepted two Kimi proofs. The third statement needed the submodule lattice import. Jobs 4894087 and 4894107 checked the Codex takeover with the original statement. The [proof records](ac_authors.tsv) account for nine lines from each route at 020f38e0 and 68504655. The compact comparison, graph exactness and top equality of #364 remain open.

AC43 identifies the zeroth homology by the two explicit quotient maps on representatives (#403). The operator calculation and the linear cokernel presentation are independent of the oscillator. AC43 does not identify the associated graded of the compact quotient or prove strictness.

AC43R repeats just RelativePair, RelativeBracket and RelativeModel after the removal of the oscillator assumption. The impact analysis and ledger filter (job 4894344) retained 18 targets. The 31 purely algebraic targets of AC43 have unchanged dependencies. Receipt 4894475 confirmed the same statement and axiom lists.

AC40 includes 13 new targets and 17 affected by extracting the native action and permitting arbitrary isomorphic full quotients in the measurements. Receipt 4894261 checked 20 theorem and ten definition records after ten fresh replays. The more general signatures of Measurements and measurements replace their old ones. Job 4894037 traced both registered orbit fields through all 20 theorem bodies at f0ad92dd78. No path reached PrimitiveOrbit.irreducible. Only Native.annihilator and theorem_8_17_signatures reached DenseOrbit.witness via the reverse implication of HC.vogan_comparison. This agrees with the explicit target condition. The result concerns the algebraic quotient and given maps. The separate smooth closure assertion is proved in #26. The passage to specific analytic maps belongs to #342, #343 and #438.

The complete AC37 archive at 5afdd924cd passed job 4893572 with Lake, Audit, Reader and test.lean. This checked 144207 declarations in 10939 modules and 52853 distinct Lean declarations in 572 chapters. The earlier duplicate label was fixed upstream. The later AC40 targets have their own evidence.

AC40R covers all ten owners affected by the change to LocalAssumptions. The dependency review and ledger filter (job 4894287) retained all 30 targets. The signatures and axiom lists agree with AC40. Receipt 4894457 verified the new records.

AC45 proves the derivation criterion by square-zero lifting and localizes it at the determinant, including a polynomial base in zero variables (#421). The result concerns any finitely presented algebra with the stated derivations. The graph complex and the specialization to the source moment still need #422 and #423.

AC46 proves #438 with the given source identification. Job 4894688 recorded seven theorems and three definitions. The regular comparison reads both projection kernels and all six arbitrary filtrations for one fixed choice of vacuum and integral. Smooth boundedness uses an arbitrary preimage inclusion. Only the implication from target symbol support to annihilator boundedness needs the target input of #151. A comparison conditional on the bound is stated separately. Field review 4894622 on 45b5944647 reached `DenseOrbit.witness` through `HC.vogan_comparison` from `smooth_bounded` and `regular_integral` only. None of the seven theorem roots reached `PrimitiveOrbit.irreducible`. Construction of the finite coordinates from the original representation is in #348.

AC40T follows the extraction of the pullback action from `Theory.InductionCartanPull` into `Theory.ActionPullback`. The import check and declaration filter (4894495) select the ten AC40 owners. The three relative owners in AC43R are unchanged. The thirty reviewed types agree with AC40R. All ten replay reports are fresh.

Full review 4894509 passed on the isolated 683eab2072 snapshot, covering AC40T and AC43R through AC45. The complete build and audit examined 147,553 declarations (106,494 theorems) in 11,566 modules. Reader and the test suite checked 54,926 distinct Lean references and 5,854 tags in 587 chapters. The twenty AC40 theorem queries reached `DenseOrbit.witness` only from `Native.annihilator` and `theorem_8_17_signatures`. None reached `PrimitiveOrbit.irreducible`. Later AC batches have separate evidence.

AC47 proves #422 for arbitrary modules over a polynomial ring on any index set, including the empty set. Receipt 4894568 recorded 33 theorems and 14 definitions, with ten fresh replays. Codex specified the extension argument and the statements first. Formal Geyser jobs 4894452 and 4894472 verified two Kimi translations. The third failed and passed after Codex takeover and a correction to the polynomial induction (jobs 4894483, 4894496, 4894515 and 4894520). The [authorship ledger](ac_authors.tsv) records the three accepted bodies, 14 Kimi lines and 11 Codex lines. The actual principal open applications are tracked in #423.

AC50 proves #452 by composing the existing section on the range, polynomial determinant and polynomial representative results. Receipt 4895026 records thirteen theorems and three definitions in two fresh modules. The open test works in the full target orbit, for all positive powers with positive prescribed rank, allowing arbitrary padding. It includes a proof of the constant product at the zero orbit and a cover indexed by the actual points, possibly empty.

AC48 proves #450 over any algebraically closed field, for any set of graph variables and arbitrary coefficient modules. Receipt 4894958 recorded sixteen theorems and the point hypothesis. There are five fresh replays. The tensor and first graph claims use elementwise powers before localization. No uniform exponent or global flatness is needed. The application to actual moment coordinates remains in #423.

AC49 proves #451. Receipt 4894922 checked sixteen theorems, four definitions and the frame structure with three fresh replays. The proof uses the two cross terms of the original chart substitution, the polarized differential of AC41 and AC45. It applies at any joint point above the open target orbit and the descended source closure at regular descent with excess at most one. It establishes local flatness on a principal neighborhood, without global flatness of the full chart.

AC53 proves #478 for the whole compact cover. The preimage calculation uses the invariant mean on regular coefficients. The orbit span is automatically finite-dimensional because its full dual embeds into a countable-dimensional algebra. Coefficients pass to tensor products, subspaces and images. Receipt 4895417 recorded 21 theorems and five definitions in four modules. There is no uniform power requirement on the kernel.

AC54 proves #479 over a commutative base ring. Lift a compact error inside the image of the first differential, then lift the cleared pairs. The prescribed sign gives a commutator. Compact exactness on the image of the shift permits division. Receipt 4895349 recorded 27 theorems, four definitions and two structures in four modules. The filtered quotient assertion identifies the extra kernel as the image of the saturation, assuming the given relation span. Applying the construction to the weighted tensor and the two losses in #364 requires #480 and #481, with #501–503 separating the Laurent, operator and fibre steps. All eight module replays in AC53–54 were fresh and the declarations use at most the three standard axioms.

AC51 proves the first projection on the vacuum quotient for any realization of the two finite parts, including uniqueness on pure classes. The arbitrary-inclusion bound uses the target direction of Lemma 8.2. Receipt 4895473 recorded seven theorems and three definitions. The subsequent removal of the former Howe scope changes imported files, so both modules are selected again after integration.

AC53A used the Lean filter (4895451) for the three affected modules after the Howe scope change. Receipt 4895495 confirms all thirteen selected types and axiom sets are unchanged. The abstract difference file and AC54 do not import that scope. The comparison of the AC54 snapshot against 7072e306e9 reported no changes.

AC55 proves #501 for every exhaustive integer filtration and every pair of generator families. A common shift puts all finitely many monomials into the relations. The resulting equality identifies the relation saturation with the kernel of the image-filtered projection, including after transport to concrete symbol spaces. Receipt 4895503 recorded 23 theorems and four definitions with only standard axioms in four fresh module replays. The concrete graph operators and comparison are still required for #480.

AC52 proves #423 on the full rank open for regular descent with excess at most one. The source module can have nilpotent layers. The target polynomial is chosen before the module and good filtration. Its killing exponent may depend on the vector. Restriction from the ambient ring uses the actual slice equations, and both graph maps are transported to complex coefficients. Receipt 4895660 recorded 23 theorems and eight definitions with standard axioms only. All six module replays were fresh. No conclusion about compact coinvariants or a filtered quotient is used here.

AC56A proves the filtered operator criterion in #502. The bracket belongs to the differences formed inside the level reached by both products. The lift of each target polynomial uses ordered composition. The actual operators are a separate application. AC57 proves #503 for the full class group by testing each vector in each power of the ideal, including the zeroth power. Both families of kernels in #481 require their own annihilation proof. Receipts 4895712 and 4895709 recorded fourteen and six theorems respectively, plus one definition each. All six module replays were fresh with at most the standard axioms.

AC51A follows the removal of the Howe inputs. The pending filter (4895478) selected both modules. Receipt 4895686 confirmed the same types and at most the three standard axioms. Both module replays were fresh. Independent field checks on edd896a9d2 (4895403) and 56a7098608 (4895575) examined all seven theorem bodies. Only Native.with_projection, Native.smooth_bounded and lemma_8_5_signatures use DenseOrbit.witness. None uses PrimitiveOrbit.irreducible directly. The projection itself and the uniqueness proof have no such input.

AC51B follows changes to the imported oscillator and quaternionic mixed parameter modules. The filter (4895767) selected all ten declarations. The dependency build of 4895776 failed. Job 4895899 and receipt 4896034 checked both modules without replay hits. All types and axiom lists agree with AC51A. On a739532180, the field check (4895790) found the target dense witness for `Native.with_projection`, `Native.smooth_bounded` and `lemma_8_5_signatures`, and no direct use of `PrimitiveOrbit.irreducible` in any of the seven theorems.

AC51C follows six changes to imported Theory files. The filter (4896050) selected the two affected modules. Both replays were fresh. Receipt 4896193 confirmed the same seven theorem and three definition types and axiom lists as AC51B. The target implication of Lemma 8.2 remains conditional.

AC63 proves #549 for associative algebras over a field using the order projections of #336. Receipt 4896182 recorded fourteen theorems, five definitions and one instance with theorem evidence. The four replays were fresh. Codex fixed the coefficient arguments and statements first. Formal Geyser jobs 4896036 and 4896045 generated and checked three [Kimi proofs](ac_authors.tsv), 36 lines in the coefficient module. The symbol quotient, PBW point test and transport in #550 and #300 still require their own proofs.

AC56 applies AC56A to the full compact action, the trace graph and one lift at a time of each target rank product. The Laurent map has the prescribed image filtration. Its symbol agrees on all representatives with Lemma 8.4 after balancing and passing to compact coinvariants. Each kernel vector is killed by a power of the chosen product at regular descents of excess at most one. This is the second loss of AC18. The separate image quotients and class calculation remain in #481. The two chapters in the batch cover 47 and 33 disjoint declarations. Strict coverage reached all 12139 modules on this tree. Receipt 4896046 records 60 theorems and 20 definitions with at most the three standard axioms and no replay hits.

AC51D follows the removal of SingularEvaluation from the imports and edits to Multiplicities and ProjectiveInput. The pending filter (4896208) selected all ten targets. Receipt 4896383 confirms seven theorems and three definitions with unchanged types and axioms, and no hits in either replay. The result uses the target direction of the general annihilator comparison. The alternative under the full moment inclusion is #543.

AC64 proves #550. The rings may be noncommutative before reduction. Receipt 4896332 recorded 27 theorems and nine definitions, with six fresh module replays. Formal Geyser jobs 4896215 and 4896234 checked three Kimi translations. The degree-zero test passed on Codex takeover (4896248, 4896268) with the same statement. The [authorship ledger](ac_authors.tsv) records 25 Kimi and 12 Codex lines. The four index tests passed in 4896328. Matching the identity symbol to this quotient in #576 and checking the isometry maps in #577 are tasks under #300.

AC59R and AC61 finish #532, #533 and #481. A bounded finite module and a regular descent of excess at most one give local exactness after compact coinvariants and on the images of all powers. The graded comparison is an isomorphism on each top rank open. The two geometric losses vanish in the integral stabilizer group and hence in the complex group for the full algebraic quotient, in both sectors and for all compatible good filtrations. Two further projections still have their own kernel classes. The target annihilator assertion is separate. Job 4896688 at e18e44f8d4 inspected all fourteen new equality theorems against both registered orbit inputs. The only field paths were to `DenseOrbit.witness` for `Model.algebraic_good_equality`, `Native.bounded_equality` and `good_bounded_signatures`. These three include the annihilator bound. The class identities do not use it. The first run of the balanced maps reached the job limit. A later dependency change removed `smoothFinite` before final review. The two disjoint batches below record only the fresh checks on the integrated revision, with 45 theorems and nine definitions. Receipt jobs 4896886 and 4896885.

AC67A and AC67R prove #593 for arbitrary complex Lie algebras, including the whole ideal and the zero quotient. Removal of smoothFinite changed five imported modules' dependencies. The first joint request had no usable final receipt after that change. The two disjoint lists on the merged revision cover the 27 targets, with no replay hits. Receipts 4896793 and 4896820 recorded 22 theorems and five definitions. The three right-span proofs use Codex statements and mathematical arguments with Kimi translations (Formal Geyser jobs 4896511 and 4896526, three matched targets, 40 proof lines). See [the attribution rows](ac_authors.tsv). No PBW kernel containment, identification with the actual oscillator or conclusion of 8.5 is assumed. The filtered comparison and remaining applications of #543 are #596, #597, #599 and #600.

AC65 proves #576. In the Rees ring the degree-zero coefficient occurs at step one in the image filtration. The polynomial and point tests also hold for the zero quotient and with redundant coordinates. Receipt 4896684 verified 22 theorems and 14 definitions, with no replay hits across five modules. No assertion about a dense orbit is used or derived here. The remaining isometry transport in P2 is #577.

AC65A follows the deletion of smoothFinite from LocalAssumptions. All five modules import the changed file. The pending filter (4896712) selected the 36 declarations. Receipt 4896768 confirmed the same types and axioms with fresh replay in all five modules.

AC72 proves #635 for arbitrary increasing multiplicative filtrations with commutative special fibre. Multiplication upstairs is on the right. The constant coefficient must belong to the ideal itself. A lower representative at every positive index suffices for an arbitrary inhomogeneous polynomial and no nonzero quotient assumption is needed. Job 4897163 recorded eight theorems and two definitions. Codex supplied the three mathematical arguments and fixed statements in RightCoefficients. Kimi supplied the [three checked bodies](ac_authors.tsv) through FormalGeyser, jobs 4897015 and 4897029. #636 applies the criterion to both PBW maps.

AC68 proves #596. For any surjective map of the incoming enveloping algebra with kernel $J$, elimination gives the isomorphism (IT2) with right multiplication intertwined. If Lie letters have order at most two, the image levels coincide at every integer for the doubled PBW filtration, including degree zero, odd degrees and the unit ideal. No filtration property of the auxiliary linear section is assumed. Job 4897133 recorded 31 theorems and 15 definitions. The PBW variety implication is separate in #599.

AC69 proves #597. For the full source isometry group the degree $n$ invariant image of any equivariant linear quotient comes from target words of length at most $\lfloor n/2\rfloor$. The identity and the projection modulo the right ideal are included. For an arbitrary stable two-sided source ideal the leading kernel statement uses only the vector space quotient, including the zero quotient. The 35 theorems and nine definitions were recorded by 4897016. The ordinary PBW variety containment and the native action remain in #599 and #600.

ATV completes IT3–IT4. Reuse the commutative assertion of 8.5 in [Ideal](../../CombUnipotent/AC/Ideal.lean), the algebraic action and cycle estimate, the AC51 pure-class projection and the AC46 integral projection. The new [stable intersection](../../CombUnipotent/AC/StableSource.lean) is the Formal Geyser translation from jobs 4900148 and 4900152. ATV rechecks the prior targets at the changed imports of the native upper bound and the two projections. Job 4900454 retained 46 targets, including 16 new declarations. All 39 theorems and seven definitions passed with the permitted axioms and no replay cache hits. Job 4900615 recorded all 46 rows. Job 4900453 on tree 3aebf20d99bac6c1801b4b44168488c7106831bc checked the root, 13101 modules and 155435 declarations. Its two separate field probes found no paths from the 39 theorems to either LocalAssumptions or LocalAssumptions.DenseOrbit. This applies to the actual normalized pairs, including zero outputs. The abstract comparison on more general models still has a conditional variant.

AIM76 proves #636, #637 and #599. The source map reverses products via the antipode. Both half moments use the same joint vector. The full Hom inclusion suffices for the variety bound on the transferred ideal. Applying this result to the actual representations remains in #600. The 11 preliminary checks for #636 were repeated after a change to the imported local structure. All 29 theorems and 13 definitions passed fresh kernel replay with the permitted axioms and no replay cache hits. No theorem has a path to a registered field. The [two scaling proofs](ac_authors.tsv) match their Formal Geyser translations in jobs 4898987 and 4899005. Record job 4899916 checked 42 rows. The build, audit, reader and field checks in job 4899863 on tree 099e998b2637600901bc45a917729610422d66e9 covered 13057 modules, 155138 declarations and 59768 distinct linked names.

AC75 proves #638, the character-theoretic step of IT2a. A finite type commutative complex algebra with an arbitrary ideal suffices, including the unit ideal. The two moment maps must have a common representative for each character annihilating the ideal. The implications on polynomial equations and the joint vector calculation required to specialize this result are #636 and #637. Receipt 4897226 recorded five theorems.

AC3 follows changes to the two scoped instances and the set difference lemma in the port. The impact review found 25 modules including the root. The two instance requests returned definition bodies. Every one of the 35 previously checked targets in the affected modules retained its type hash and axiom list. Fresh replay and receipt generation (jobs 4883979 and 4884043) both exited successfully. Independent Lake job 4884035 built both cover modules on the same revision with no diagnostics in the port.

AC2 proves the polynomial model of 8.4 for any compatible good filtration, including both sheets and the zero quotient. It proves the matching algebraic independence theorem and the two-stage order deduction. The field inspection in job 4883880 used the same revision as AC2, built the regular comparison and checked all eight requested paths. At that revision both 8.7 and 8.9 called `SkewDegenerations.move` through `closure_eq`. The first used both spaces, the second only the target. The paths for `regular_inclusion`, `Model.lemma_8_8` and `Model.regular_bound` used the target. AC7 discharges this input. Both `Model.bounded_of_realizes` and `Model.regular_bound` use `GradedSupport.compare` for source and target. The latter also uses `FockLength.finite`. These checks supplement the statement review.

The regular comparison with a geometric sum in `Model.theorem_8_17` starts at a rank-ideal power bound. `Model.upper_via` assumes an explicit homomorphism satisfying the reduced formula. AC2 records `GeometricMap`, `HomogeneousEvaluation`, `TangentCriterion`, `VoganComparison` and `AlgebraicLength` as proof targets. The [step index](ac_steps.tsv) records the dependence on the real oscillator, smooth quotient, and summed weak equality in the paper's application. R175–R180 prove the effective detection required in AC21.

## Reusing evidence

1. Check the entry, current issue and replay rows before working. Reuse a
   proof across restatements and follow the remaining scope. A paper revision
   calls for a new comparison of the statement and hypotheses. Repeat the
   kernel check only when its inputs changed or evidence is missing or invalid.
2. Compare each candidate revision with the current sources, including local
   edits. Check the toolchain, dependency pins, build options, owning module,
   transitive imports and any separate specification. Use `lean4hpc impact`
   on changed modules to obtain their downstream users. Review the result
   and include affected owners and specification modules. Treat a changed
   global environment as affecting every batch. A docs-only edit needs only
   the relevant document and reference checks.
3. Pass only reviewed batch IDs and the union of affected modules to
   [Replay.lean](Replay.lean). The program uses this supplied source review.
   It does not infer freshness from a name or a type hash. Leave a batch out
   if its inputs cannot be confirmed. For an unchanged checkout at 43feabf
   with the ledger installed, the command below filters a proposed manifest.
   Replace `-` with a comma-separated list of affected modules when needed.
   Run Lean on a CPU node from the Lean project directory.

```sh
p=blueprint/papers
lean --run "$p/Replay.lean" pending "$p/replays.tsv" R103,R108,R109,R110,R111,R114,R117,R120 - proposed.json >remaining.json
```

4. Submit only the remaining targets. An empty array needs no job. Use
   fresh replay and fresh result review for each new batch. Check the job exit
   and the input versions. A change to a specification or to the requested
   declaration kind is a separate check. Retain the original target records.
5. From an accepted `lean4hpc result` JSON file, generate rows with
   `lean --run blueprint/papers/Replay.lean record BATCH RESULT.json`.
   The tool rejects failed jobs, changed sources, cached replays, unconfirmed
   targets and nonstandard axioms. Review the rows before appending. Record
   the batch, revision and scope here. Link the proof in the blueprint,
   update the concordance and issue, and keep missing cases visible.
