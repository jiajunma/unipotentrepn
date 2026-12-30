import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Reading a sum of dual functionals is additive -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Reading a sum of dual functionals is additive. -/
theorem matrix_dual_read_add (l m : Dual ℂ X) (t : S ⊗[ℂ] X) :
    read (l + m) t = read l t + read m t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp [read_pure, add_smul]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel

end BMSZ.Theory.LeviExtension.Effective
