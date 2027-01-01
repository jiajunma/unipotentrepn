import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- Restriction of the multiplier gives the positive parabolic character. -/
theorem orbit_factor_character (R : OrbitModel Q p K.subtype δ μ) : ∃ χ : Q →* ℝ, (∀ a : Q, χ a = (δ (a : G) : ℝ)) ∧ ∀ a : Q, 0 < χ a := by
  have h1 : δ (1 : G) = 1 := R.one (1 : K)
  refine ⟨{ toFun := fun a : Q => (δ (a : G) : ℝ)
            map_one' := by
              change (δ (1 : G) : ℝ) = 1
              simp only [h1, NNReal.coe_one]
            map_mul' := by
              intro a b
              change (δ ((a : G) * (b : G)) : ℝ) =
                (δ (a : G) : ℝ) * (δ (b : G) : ℝ)
              rw [R.covariant (a : G) a.2 (b : G), NNReal.coe_mul] }, ?_, ?_⟩
  · intro a
    rfl
  · intro a
    change (0 : ℝ) < (δ (a : G) : ℝ)
    exact NNReal.coe_pos.mpr (R.positive _)

end BMSZ.Theory.LeviExtension
