import CombUnipotent.Symmetric.MarkedCharacterDifferential
import CombUnipotent.Symmetric.MarkedCircleLift

/-! # The unique differential on ordinary tori and on the determinant cover -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Det

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V)

theorem exists_differential (χ : x.torus u →* ℂ) (h : Continuous χ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B ray χ d :=
  exists_cartan_differential B ray ray_zero ray_add ray_path χ h

theorem exists_lift_differential (χ : x.detCover →* ℂ) (h : Continuous χ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B up χ d :=
  exists_cartan_differential B up up_zero up_add up_path χ h

theorem differential_weight_iff (χ : x.torus u →* ℂ) (w : Fin n → ℤ) :
    HasCartanDifferential B ray χ (weight B fun i ↦ (w i : ℂ) / 2) ↔ HasWeight χ w := by
  unfold HasCartanDifferential HasWeight
  simp only [weight_derivative]

theorem differential_lift_weight_iff (χ : x.detCover →* ℂ) (w : Fin n → ℤ) :
    HasCartanDifferential B up χ (weight B fun i ↦ (w i : ℂ) / 2) ↔ HasLiftWeight χ w := by
  unfold HasCartanDifferential HasLiftWeight
  simp only [weight_derivative]

/-- Recover all values on the image of the exponential. Split signs may
still distinguish two characters with the same differential. -/
theorem exp_differential {χ : x.torus u →* ℂ} {d : Dual ℂ (diagonalLie B)}
    (h : HasCartanDifferential B ray χ d) (v : x.motions u) :
    χ (ray v) = Complex.exp (d ((diagonalEquiv B).symm v.val)) :=
  h.exp ray_zero ray_add v

theorem exp_lift_differential {χ : x.detCover →* ℂ} {d : Dual ℂ (diagonalLie B)}
    (h : HasCartanDifferential B up χ d) (v : x.motions true) :
    χ (up v) = Complex.exp (d ((diagonalEquiv B).symm v.val)) :=
  h.exp up_zero up_add v

end BMSZ.Counting.Symmetric.Marked.Cartan
