import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Move the scalar r from the second tensor factor to the first -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]

/-- Move the scalar r from the second tensor factor to the first. -/
theorem graph_scalar_tensor (r : R) : (1 : F) ⊗ₜ[R] (algebraMap R B r) = (algebraMap R F r) ⊗ₜ[R] (1 : B) := by
  have hB : algebraMap R B r = r • (1 : B) := by
    rw [Algebra.smul_def, mul_one]
  have hF : algebraMap R F r = r • (1 : F) := by
    rw [Algebra.smul_def, mul_one]
  rw [hB, hF, TensorProduct.smul_tmul]

end BMSZ.Theory.LeviExtension.Effective
