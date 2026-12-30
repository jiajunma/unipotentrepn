import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Variable evaluation recovers the corresponding coordinate function -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Variable evaluation recovers the corresponding coordinate function. -/
theorem total_coordinate_entry (l : Dual ℂ X) :
    ((MvPolynomial.aeval (totalCoefficient u c d) : MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] ↥(target u c d)) (MvPolynomial.X (some l))).val = fun g : G ↦ read l (u g) := by
  rw [MvPolynomial.aeval_X]
  rfl

end BMSZ.Theory.LeviExtension.Effective
