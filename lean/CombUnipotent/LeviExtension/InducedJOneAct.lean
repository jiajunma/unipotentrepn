import CombUnipotent.LeviExtension.InducedJOneStable
import CombUnipotent.LeviExtension.InducedJOneScalar
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The chosen Levi operators preserve the evaluation subspace. -/
theorem sectionValues_levi (S : Sections D X Y) (p : Q) (x : X.V) (hx : x ∈ sectionValues S) :
    X.act (S.levi p) x ∈ sectionValues S := by
  have hne : (Real.sqrt (D.δ p) : ℂ) ≠ 0 :=
    section_normalization_ne_zero D p
  have hmem :
      (Real.sqrt (D.δ p) : ℂ) • X.act (S.levi p) x ∈ sectionValues S := by
    simpa only [normalizedOperator, LinearMap.smul_apply] using
      (sectionValues_normalized S p x hx)
  have h := (sectionValues S).smul_mem ((Real.sqrt (D.δ p) : ℂ)⁻¹) hmem
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
  exact h

end BMSZ.Theory.LeviExtension
