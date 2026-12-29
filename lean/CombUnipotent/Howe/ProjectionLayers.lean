import CombUnipotent.Howe.ProjectionSubspace
import CombUnipotent.Analysis.NativeQuotient

/-!
# Every layer of a realized action

Use the quotient topology on the closed invariant subspace modulo
its intersection with another closed invariant subspace. Finite
vectors map onto the finite vectors of this very quotient.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open BMSZ.Howe.Scale Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation
variable {S : ClassicalGroup} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {σ : S.G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}
  {n : ℤ} {s : Cover (ClassicalLift.Points S) S.space}
  {M : HC (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n) X}
  (r : RealizesFinite d σ M j) (a : CasselmanWallach d σ)
  (hs : ClassicalCover (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n))
  (U : Invariant σ)
  (V : Invariant σ)

include a in
theorem layer_category : CasselmanWallach d (onLayer U V) := by
  have b := restricted_category a U
  have := b.poly
  have := b.separated
  have := b.count
  let : UniformSpace U.val := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup U.val := isUniformAddGroup_of_addCommGroup
  have := b.complete
  have := over_closed U V
  have := first_quotient (over U V)
  exact b.descend (over U V).mkQL (over U V).isOpenMap_mkQ (over U V).mkQ_surjective
    (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ (over U V).toAddSubgroup)

include r a hs in
theorem layer_realization :
    ∃ T : HC (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n)
        (FinitePart S (onLayer U V)),
      T.FiniteLength ∧
      RealizesFinite d (onLayer U V) T (FinitePart S (onLayer U V)).subtype := by
  obtain ⟨N,l,b⟩ := subspace_realization r a hs U
  obtain ⟨T,t,f,_⟩ := finite_projection b (restricted_category a U).toSmoothModerate
    (layer_category a U V) (over U V).mkQL (over U V).mkQ_surjective (fun _ _ ↦ rfl) hs l
  exact ⟨T,t,f⟩

end BMSZ.Theory.Paper.Howe
