import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Scalar multiples of the functional scale read -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Scalar multiples of the functional scale read. -/
theorem matrix_dual_read_scalar (z : ℂ) (l : Dual ℂ X) (t : S ⊗[ℂ] X) : read (z • l) t = z • read l t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [read_pure, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, smul_add]

end BMSZ.Theory.LeviExtension.Effective
