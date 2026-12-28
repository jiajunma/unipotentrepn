import CombUnipotent.Theory.WavefrontColumnLocal
import CombUnipotent.Analysis.PositivePeterSeparation

/-! # Detection of vector-valued functions by compact finite kernels -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [CompleteSpace X]
    (m : Measure H) [IsFiniteMeasure m] [m.IsOpenPosMeasure]

theorem detect (Z : Submodule ℂ X) {F : H → X} (hF : Continuous F)
    (h : ∀ κ : H → ℂ, Continuous κ → FiniteKernel κ →
      (∫ z, κ z • F z ∂m) ∈ Z) (a : H) : F a ∈ Z.topologicalClosure := by
  let V := Z.topologicalClosure
  have : IsClosed (V : Set X) := Z.isClosed_topologicalClosure
  by_contra hn
  have he : V.mkQL (F a) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero V).mp hn
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) he
  let D := L.comp V.mkQL
  apply hL
  apply Kernels.detect (dk := m) (Kernels.separates_compact H)
    (f := fun z ↦ D (F z)) (D.continuous.comp hF) _ a
  intro κ hκ hfin
  have hi : Integrable (fun z ↦ κ z • F z) m :=
    (hκ.smul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : V.mkQL (∫ z, κ z • F z ∂m) = 0 :=
    (Submodule.Quotient.mk_eq_zero V).mpr (Z.le_topologicalClosure (h κ hκ hfin))
  have e : D (∫ z, κ z • F z ∂m) = 0 := by
    rw [show D = L.comp V.mkQL from rfl,ContinuousLinearMap.comp_apply,hz,map_zero]
  rw [← D.integral_comp_comm hi] at e
  simpa only [map_smul,smul_eq_mul] using e

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
