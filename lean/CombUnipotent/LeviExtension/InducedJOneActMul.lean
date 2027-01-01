import CombUnipotent.LeviExtension.InducedJOneMul
import CombUnipotent.LeviExtension.InducedJOneScalar
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Removing the normalization yields the product law on values. -/
theorem levi_on_values_mul (S : Sections D X Y) (p q : Q) (x : X.V) (hx : x ∈ sectionValues S) : X.act (S.levi (p*q)) x = X.act (S.levi p) (X.act (S.levi q) x) := by
  have h := normalizedOperator_on_values_mul S p q x hx
  have h1 :
      (Real.sqrt (D.δ (p*q)) : ℂ) • X.act (S.levi (p*q)) x =
        (Real.sqrt (D.δ p) : ℂ) •
          X.act (S.levi p)
            ((Real.sqrt (D.δ q) : ℂ) • X.act (S.levi q) x) := by
    simpa only [normalizedOperator, LinearMap.smul_apply] using h
  rw [map_smul] at h1
  rw [← mul_smul, ← modulus_product D p q] at h1
  have hne : (Real.sqrt (D.δ (p*q)) : ℂ) ≠ 0 :=
    section_normalization_ne_zero D (p*q)
  have h' := congrArg
    (fun z : X.V => ((Real.sqrt (D.δ (p*q)) : ℂ)⁻¹) • z) h1
  simpa only [← mul_smul, inv_mul_cancel₀ hne, one_smul] using h'

end BMSZ.Theory.LeviExtension
