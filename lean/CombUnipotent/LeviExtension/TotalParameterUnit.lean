import CombUnipotent.LeviExtension.TotalCoordinateParameter
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The constant-c parameter is invertible in the target subalgebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- The constant-c parameter is invertible in the target subalgebra. -/
theorem total_parameter_unit (hcd : c * d = 1) :
    IsUnit (MvPolynomial.aeval (totalCoefficient u c d)
      (MvPolynomial.X (none : Option (Dual ℂ X)) :
        MvPolynomial (Option (Dual ℂ X)) ℂ)) := by
  let a := MvPolynomial.aeval (totalCoefficient u c d)
    (MvPolynomial.X (none : Option (Dual ℂ X)) :
      MvPolynomial (Option (Dual ℂ X)) ℂ)
  let y : target u c d := ⟨fun _ : G ↦ d, second_mem u c d⟩
  have ha : a.val = fun _ : G ↦ c := total_coordinate_parameter u c d
  have h1 : a * y = 1 := by
    apply Subtype.ext
    funext g
    change a.val g * y.val g = 1
    rw [ha]
    change c * d = 1
    exact hcd
  have h2 : y * a = 1 := by
    rw [mul_comm]
    exact h1
  exact ⟨{ val := a, inv := y, val_inv := h1, inv_val := h2 }, rfl⟩

end BMSZ.Theory.LeviExtension.Effective
