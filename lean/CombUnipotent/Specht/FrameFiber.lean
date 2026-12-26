import CombUnipotent.Specht.EvenPair
import CombUnipotent.CountingProof.WeylDiagonal

/-! # Matching the two frame conventions on a pair of equal size -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Perm I) V)
  (σ : Representation ℂ (Perm I) W)

/-- In the transversal model the false coordinate carries the sign character.
It must be the second block in the ordered bipartition model. -/
def half (I : Type) : I ⊕ I ≃ Doubled I where
  toFun := Sum.elim (fun i ↦ (i,true)) (fun i ↦ (i,false))
  invFun x := if x.2 then Sum.inl x.1 else Sum.inr x.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

omit [Fintype I] in
@[simp] theorem half_left (i : I) : half I (.inl i) = (i,true) := rfl
omit [Fintype I] in
@[simp] theorem half_right (i : I) : half I (.inr i) = (i,false) := rfl

omit [Fintype I] in
theorem block_both (x : SignedPerm I × SignedPerm I) :
    (block (half I) x).π = both x.2.π x.1.π := by
  apply Equiv.ext
  rintro ⟨i,_|_⟩
  · exact block_right (half I) x i
  · exact block_left (half I) x i

omit [Fintype I] in
theorem pure_both (p q : Perm I) :
    block (half I) (permute q,permute p) = permute (both p q) := by
  refine SignedPerm.ext (block_both _) (funext ?_)
  rintro ⟨i,_|_⟩
  · exact block_sign_right (half I) _ i
  · exact block_sign_left (half I) _ i

theorem half_phase (x : SignedPerm I × SignedPerm I) :
    Paired.phase (block (half I) x) 1 = parity x.2 := by
  refine prod_congr rfl (fun i _ ↦ ?_)
  exact block_sign_right (half I) x i

def fiber : Representation ℂ (Perm I × Perm I) (V →ₗ[ℂ] W) :=
  linHom (ρ.comp (MonoidHom.snd _ _)) (σ.comp (MonoidHom.fst _ _))

theorem fiber_action (x : SignedPerm I × SignedPerm I) (A : V →ₗ[ℂ] W) :
    promote (fiber ρ σ) x A = parity x.2 • (σ x.1.π ∘ₗ A ∘ₗ ρ x.2.π⁻¹) := rfl

omit [Fintype I] in
theorem inv_both (p q : Perm I) : (both p q)⁻¹ = both p⁻¹ q⁻¹ := rfl

theorem action_block (x : SignedPerm I × SignedPerm I) (F : Paired.model ρ σ) :
    (action ρ σ (block (half I) x) F).val 1 = promote (fiber ρ σ) x (F.val 1) := by
  rw [action_eval,block_both,inv_both,mul_one,← one_mul (both _ _),phase_both,
    half_phase,frame_eq,inv_inv,fiber_action]

end BMSZ.Counting.Wreath
