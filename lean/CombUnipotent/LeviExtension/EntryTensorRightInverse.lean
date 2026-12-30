import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EntryTensorRelations

/-! # Induction on Z proves the required right inverse identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Induction on Z proves the required right inverse identity. -/
theorem entry_tensor_right_inverse (b : ι → B)
    (f :
      ((Ω ⊗[ℂ] M) ⧸
        (Submodule.span Ω
          (Set.range (fun v : ι × (Ω ⊗[ℂ] M) ↦
            actionExtension Ω B M (b v.1) v.2 -
              algebraMap B Ω (b v.1) • v.2)))) →ₗ[Ω] (Ω ⊗[B] M))
    (g :
      (Ω ⊗[B] M) →ₗ[Ω]
        ((Ω ⊗[ℂ] M) ⧸
          (Submodule.span Ω
            (Set.range (fun v : ι × (Ω ⊗[ℂ] M) ↦
              actionExtension Ω B M (b v.1) v.2 -
                algebraMap B Ω (b v.1) • v.2)))))
    (hf : ∀ (z : Ω) (m : M),
      f ((Submodule.span Ω
        (Set.range (fun v : ι × (Ω ⊗[ℂ] M) ↦
          actionExtension Ω B M (b v.1) v.2 -
            algebraMap B Ω (b v.1) • v.2))).mkQ (z ⊗ₜ[ℂ] m)) =
        z ⊗ₜ[B] m)
    (hg : ∀ (z : Ω) (m : M),
      g (z ⊗ₜ[B] m) =
        (Submodule.span Ω
          (Set.range (fun v : ι × (Ω ⊗[ℂ] M) ↦
            actionExtension Ω B M (b v.1) v.2 -
              algebraMap B Ω (b v.1) • v.2))).mkQ (z ⊗ₜ[ℂ] m))
    : Function.RightInverse g f := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u m =>
      rw [hg u m, hf u m]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

end BMSZ.Theory.LeviExtension.Effective
