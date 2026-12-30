import CombUnipotent.LeviExtension.TotalDualValue
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The two annihilation conditions are equivalent -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- The two annihilation conditions are equivalent. -/
theorem total_dual_annihilator (U : Submodule ℂ X) (w : Dual ℂ X →ₗ[ℂ] target u c d)
    (hw : ∀ l : Dual ℂ X, totalCoefficient u c d (some l) = w l) :
    (∀ l : Dual ℂ X, (∀ x : ↥U, l (x : X) = 0) → w l = 0) ↔
      (∀ l : Dual ℂ X, (∀ x : ↥U, l (x : X) = 0) → ∀ g : G, read l (u g) = 0) := by
  have haux : ∀ l : Dual ℂ X, w l = 0 ↔ ∀ g : G, read l (u g) = 0 := by
    intro l
    rw [← hw l]
    constructor
    · intro h g
      have h' := congrArg (fun a : target u c d ↦ (a : G → S) g) h
      exact h'
    · intro h
      apply Subtype.ext
      funext g
      exact h g
  constructor
  · intro h l hl
    exact (haux l).mp (h l hl)
  · intro h l hl
    exact (haux l).mpr (h l hl)

end BMSZ.Theory.LeviExtension.Effective
