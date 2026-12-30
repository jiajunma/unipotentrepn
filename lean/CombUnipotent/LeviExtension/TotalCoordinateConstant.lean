import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Evaluation of a constant polynomial gives its scalar in the ambient algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Evaluation of a constant polynomial gives its scalar in the ambient algebra. -/
theorem total_coordinate_constant (a : ℂ) :
    ((MvPolynomial.aeval (totalCoefficient u c d)) (MvPolynomial.C a)).val =
      algebraMap ℂ (G → S) a := by
  rw [MvPolynomial.aeval_C]
  rfl

end BMSZ.Theory.LeviExtension.Effective
