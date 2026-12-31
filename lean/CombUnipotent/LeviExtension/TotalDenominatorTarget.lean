import CombUnipotent.LeviExtension.TotalDenominatorGenerator
import CombUnipotent.LeviExtension.TotalCoordinateConstant
import CombUnipotent.LeviExtension.TotalDenominatorAdd
import CombUnipotent.LeviExtension.TotalDenominatorMul
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Algebra-generated elements admit powers of c as denominators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Algebra-generated elements admit powers of c as denominators. -/
theorem total_denominator_target (hcd : c * d = 1) (z : G → S)
    (hz : z ∈ target u c d) :
    ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      z * (fun _ : G ↦ c) ^ n =
        (MvPolynomial.aeval (totalCoefficient u c d) p).val := by
  change z ∈ Algebra.adjoin ℂ (Set.range (generators u c d)) at hz
  refine Algebra.adjoin_induction
    (motive := fun x _ ↦ ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      x * (fun _ : G ↦ c) ^ n =
        (MvPolynomial.aeval (totalCoefficient u c d) p).val)
    ?_ ?_ ?_ ?_ hz
  · rintro x ⟨i, rfl⟩
    exact total_denominator_generator u c d hcd i
  · intro r
    refine ⟨0, MvPolynomial.C r, ?_⟩
    simpa using (total_coordinate_constant u c d r).symm
  · intro x y hx hy ihx ihy
    exact total_denominator_add u c d x y ihx ihy
  · intro x y hx hy ihx ihy
    exact total_denominator_mul u c d x y ihx ihy

end BMSZ.Theory.LeviExtension.Effective
