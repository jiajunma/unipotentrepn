import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EntryTensorRelations

/-! # The representative formulas extend to a left inverse on all quotient classes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- The representative formulas extend to a left inverse on all quotient classes. -/
theorem entry_tensor_left_inverse (b : ι → B)
    (f : ((Ω ⊗[ℂ] M) ⧸ entryTensorRelations Ω B M b) →ₗ[Ω] (Ω ⊗[B] M))
    (g : (Ω ⊗[B] M) →ₗ[Ω] ((Ω ⊗[ℂ] M) ⧸ entryTensorRelations Ω B M b))
    (hf : ∀ (z : Ω) (m : M),
      f ((entryTensorRelations Ω B M b).mkQ (z ⊗ₜ[ℂ] m)) = z ⊗ₜ[B] m)
    (hg : ∀ (z : Ω) (m : M),
      g (z ⊗ₜ[B] m) = (entryTensorRelations Ω B M b).mkQ (z ⊗ₜ[ℂ] m)) :
    Function.LeftInverse g f := by
  have hT : ∀ e : Ω ⊗[ℂ] M,
      g (f ((entryTensorRelations Ω B M b).mkQ e)) =
        (entryTensorRelations Ω B M b).mkQ e := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul z m =>
        rw [hf z m, hg z m]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  intro x
  have hs : Function.Surjective (entryTensorRelations Ω B M b).mkQ :=
    Submodule.mkQ_surjective _
  obtain ⟨e, he⟩ := hs x
  subst x
  exact hT e

end BMSZ.Theory.LeviExtension.Effective
