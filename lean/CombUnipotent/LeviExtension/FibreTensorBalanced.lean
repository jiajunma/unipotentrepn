import CombUnipotent.LeviExtension.FibrePointScalar
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Construct the balanced A-linear forward map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

/-- Construct the balanced A-linear forward map. -/
theorem fibre_tensor_balanced (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A]
    [Algebra ℂ A] [Algebra A Ω] [IsScalarTower ℂ A Ω] [AddCommGroup N]
    [Module ℂ N] [Module A N] [IsScalarTower ℂ A N] (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) :
    ∃ f : N →ₗ[A]
        (Ω ⊗[ℂ] (N ⧸ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)))),
      ∀ n : N,
        f n =
          (1 : Ω) ⊗ₜ[ℂ]
            (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)).mkQ n := by
  let J : Submodule A N :=
    RingHom.ker χ.toRingHom • (⊤ : Submodule A N)
  have htarget (a : A) (x : N ⧸ J) :
      (1 : Ω) ⊗ₜ[ℂ] (χ a • x) =
        a • ((1 : Ω) ⊗ₜ[ℂ] x) := by
    calc
      (1 : Ω) ⊗ₜ[ℂ] (χ a • x) =
          (χ a • (1 : Ω)) ⊗ₜ[ℂ] x := by
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      _ = (a • (1 : Ω)) ⊗ₜ[ℂ] x := by
        apply congrArg (fun z : Ω => z ⊗ₜ[ℂ] x)
        simp only [Algebra.smul_def, mul_one]
        exact (hχ a).symm
      _ = a • ((1 : Ω) ⊗ₜ[ℂ] x) := by
        simp only [TensorProduct.smul_tmul']
  refine
    ⟨{ toFun := fun n => (1 : Ω) ⊗ₜ[ℂ] J.mkQ n
       map_add' := by
         intro x y
         change (1 : Ω) ⊗ₜ[ℂ] J.mkQ (x + y) =
           (1 : Ω) ⊗ₜ[ℂ] J.mkQ x + (1 : Ω) ⊗ₜ[ℂ] J.mkQ y
         rw [map_add, TensorProduct.tmul_add]
       map_smul' := by
         intro a n
         change (1 : Ω) ⊗ₜ[ℂ] J.mkQ (a • n) =
           a • ((1 : Ω) ⊗ₜ[ℂ] J.mkQ n)
         have hq : J.mkQ (a • n) = χ a • J.mkQ n :=
           fibre_point_scalar A N χ a n
         rw [hq]
         exact htarget a (J.mkQ n) }, ?_⟩
  intro n
  rfl

end BMSZ.Theory.LeviExtension.Effective
