import CombUnipotent.LeviExtension.CartanLayerLength

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- Scalar annihilation after scalar extension. -/
theorem lattice_tensor_scalar (a : A) (ha : a ∈ Module.annihilator A M) :
    algebraMap A B a ∈ Module.annihilator B (B ⊗[A] M) := by
  rw [Module.mem_annihilator] at ha ⊢
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp [smul_add, hu, hv]
  | tmul b m =>
      have hm : a • m = 0 := ha m
      have h0 : b ⊗ₜ[A] (a • m) = 0 := by simp [hm]
      first
      | have hP : a • (b ⊗ₜ[A] m) = b ⊗ₜ[A] (a • m) := by
          first
          | (rw [TensorProduct.tmul_smul] <;> done)
          | (rw [TensorProduct.smul_tmul] <;> done)
          | exact
              (show (a • b) ⊗ₜ[A] m = a • (b ⊗ₜ[A] m) from by
                  first
                  | (rw [TensorProduct.smul_tmul] <;> done)
                  | (rw [← TensorProduct.smul_tmul] <;> done)
                  | (rw [TensorProduct.tmul_smul] <;> done)
                  | (rw [← TensorProduct.tmul_smul] <;> done)
                  | (rw [TensorProduct.smul_tmul'] <;> done)
                  | (rw [← TensorProduct.smul_tmul'] <;> done)).symm.trans
                (show (a • b) ⊗ₜ[A] m = b ⊗ₜ[A] (a • m) from by
                  first
                  | (rw [TensorProduct.tmul_smul] <;> done)
                  | (rw [← TensorProduct.tmul_smul] <;> done)
                  | (rw [TensorProduct.smul_tmul] <;> done)
                  | (rw [← TensorProduct.smul_tmul] <;> done)
                  | (rw [TensorProduct.smul_tmul'] <;> done)
                  | (rw [← TensorProduct.smul_tmul'] <;> done))
        rw [IsScalarTower.algebraMap_smul]
        exact hP.trans h0
      | exact by simp [← Algebra.smul_def, hm]
      | exact by simp [← Algebra.smul_def, TensorProduct.smul_tmul, hm]
      | exact by simp [← Algebra.smul_def, TensorProduct.tmul_smul, hm]
      | exact by simp [IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul, hm]
      | exact by simp [IsScalarTower.algebraMap_smul, TensorProduct.smul_tmul, hm]

end BMSZ.Theory.LeviExtension.Effective
