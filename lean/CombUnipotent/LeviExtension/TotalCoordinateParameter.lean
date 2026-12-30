import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Evaluate the coordinate polynomial at the none variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Evaluate the coordinate polynomial at the none variable. -/
theorem total_coordinate_parameter :
    ((MvPolynomial.aeval (totalCoefficient u c d))
      (MvPolynomial.X (none : Option (Dual ℂ X)) :
        MvPolynomial (Option (Dual ℂ X)) ℂ)).val =
      (fun _ : G ↦ c) := by
  rw [MvPolynomial.aeval_X]
  rfl

end BMSZ.Theory.LeviExtension.Effective
