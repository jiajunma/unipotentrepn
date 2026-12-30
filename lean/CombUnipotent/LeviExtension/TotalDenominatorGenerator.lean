import CombUnipotent.LeviExtension.TotalCoordinateParameter
import CombUnipotent.LeviExtension.TotalCoordinateEntry
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Each generator has the required numerator polynomial and power of c -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Each generator has the required numerator polynomial and power of c. -/
theorem total_denominator_generator (hcd : c * d = 1) (i : Fin (finrank ℂ X) ⊕ Bool) : ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ, generators u c d i * (fun _ : G ↦ c) ^ n = ((MvPolynomial.aeval (totalCoefficient u c d)) p).val := by
  rcases i with j | b
  · refine ⟨0, (MvPolynomial.X (some ((Module.finBasis ℂ X).coord j) : Option (Dual ℂ X)) :
      MvPolynomial (Option (Dual ℂ X)) ℂ), ?_⟩
    rw [pow_zero, mul_one, total_coordinate_entry u c d]
    rfl
  · cases b with
    | true =>
        refine ⟨0, (MvPolynomial.X (none : Option (Dual ℂ X)) :
          MvPolynomial (Option (Dual ℂ X)) ℂ), ?_⟩
        rw [pow_zero, mul_one, total_coordinate_parameter u c d]
        rfl
    | false =>
        refine ⟨1, (1 : MvPolynomial (Option (Dual ℂ X)) ℂ), ?_⟩
        rw [pow_one, map_one]
        funext g
        change d * c = (1 : S)
        rw [mul_comm]
        exact hcd

end BMSZ.Theory.LeviExtension.Effective
