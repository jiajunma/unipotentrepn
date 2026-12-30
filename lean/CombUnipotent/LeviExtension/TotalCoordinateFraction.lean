import CombUnipotent.LeviExtension.TotalDenominatorTarget
import CombUnipotent.LeviExtension.TotalCoordinateParameter
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Lift the coordinate fraction representation to the target subalgebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Lift the coordinate fraction representation to the target subalgebra. -/
theorem total_coordinate_fraction (hcd : c * d = 1) (z : target u c d) :
    ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      z * (MvPolynomial.aeval (totalCoefficient u c d)
        (MvPolynomial.X (none : Option (Dual ℂ X)) :
          MvPolynomial (Option (Dual ℂ X)) ℂ)) ^ n =
        MvPolynomial.aeval (totalCoefficient u c d) p := by
  obtain ⟨n, p, hp⟩ :=
    total_denominator_target u c d hcd z.val z.property
  refine ⟨n, p, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow,
    total_coordinate_parameter u c d]
  exact hp

end BMSZ.Theory.LeviExtension.Effective
