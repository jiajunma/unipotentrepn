import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorMove
import CombUnipotent.LeviExtension.InducedFactorFiber

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Equality of two values of a lift forces its arguments to lie in one fibre. -/
theorem flag_lift_cancel (R : Flag Q p K.subtype δ) (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (u v : K) (e : T u = T v) : ((u * v⁻¹ : K) : G) ∈ Q := by
  have h1 : p ((u : G) * g) = p ((v : G) * g) := by
    rw [← hp u, ← hp v]
    exact congrArg (fun k : K => p (k : G)) e
  have h2 := flag_right_translate R _ _ h1 g⁻¹
  have e1 : ((u : G) * g) * g⁻¹ = (u : G) := by group
  have e2 : ((v : G) * g) * g⁻¹ = (v : G) := by group
  rw [e1, e2] at h2
  exact flag_fibre_equation R u v h2

end BMSZ.Theory.LeviExtension
