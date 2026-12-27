import CombUnipotent.Analysis.IntegralGradedProduct
import CombUnipotent.Analysis.QuotientDualGenerated

/-! # Dual separation and compact averaging on Hausdorff quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical


open MeasureTheory QuotientDual
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]

theorem separating [T2Space X] : SeparatingDual ℂ X := by
  let : Module ℝ X := Module.compHom X (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  let : LocallyConvexSpace ℝ X :=
    (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  exact ⟨fun x hx ↦ (RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx).imp
      fun f hf hf' ↦ by simp [hf'] at hf⟩

theorem separating_quotient {S : Submodule ℂ X} (hS : IsClosed (S : Set X)) :
    SeparatingDual ℂ (X ⧸ S) := by
  have := polynormable_quotient S
  exact separating

theorem separating_sum {I : Type*} {X : I → Type*}
    [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
    (h : ∀ j, SeparatingDual ℂ (X j)) : SeparatingDual ℂ (∀ j, X j) := by
  constructor
  intro x hx
  have ht : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩ := ht
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hi
  exact ⟨L.comp (ContinuousLinearMap.proj i),hL⟩

variable {D K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [SecondCountableTopology K] {dk : Measure K}
  [IsFiniteMeasure dk] {i : K → D}

theorem accepts_quotient {U : Type*} [AddCommGroup U] [Module ℂ U]
    [UniformSpace U] [IsUniformAddGroup U] [PolynormableSpace ℂ U]
    [FirstCountableTopology U] [CompleteSpace U]
    (S : Submodule ℂ U) {σ : D → (U ⧸ S) →L[ℂ] (U ⧸ S)}
    (hc : ∀ x, Continuous fun k ↦ σ (i k) x) :
    Accepts dk i σ {κ | Continuous κ} := by
  have := polynormable_quotient S
  have := first_quotient S
  let : UniformSpace (U ⧸ S) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (U ⧸ S) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (U ⧸ S) := QuotientAddGroup.completeSpace_right U S.toAddSubgroup
  exact accepts_compact hc

end BMSZ.Analysis.SectionTen.Moment
