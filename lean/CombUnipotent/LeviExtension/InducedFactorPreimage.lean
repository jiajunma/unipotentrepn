import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorMove
import CombUnipotent.LeviExtension.InducedFactorFiber

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Every target lies in the fibre of some value of the lift. -/
theorem flag_lift_preimage (R : Flag Q p K.subtype δ) (g : G) (T : K → K)
    (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (y : K) :
    ∃ k : K, ((y * (T k)⁻¹ : K) : G) ∈ Q := by
  obtain ⟨k, hk⟩ := R.onto (p ((y : G) * g⁻¹))
  change p (k : G) = p ((y : G) * g⁻¹) at hk
  have htranslate : p ((k : G) * g) = p (y : G) := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (flag_right_translate R (k : G) ((y : G) * g⁻¹) hk g)
  exact ⟨k, flag_fibre_equation R y (T k) ((hp k).trans htranslate).symm⟩

end BMSZ.Theory.LeviExtension
