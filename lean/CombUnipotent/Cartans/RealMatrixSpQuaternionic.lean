import CombUnipotent.Cartans.RealMatrixSpWeyl
import CombUnipotent.Cartans.QuatStabilizers

/-! # Changing the pair convention and removing empty blocks in the quaternionic cases -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

namespace Q
open Roots
variable {K : Type}

def only (k : ℕ) : Fin k ≃ Fin k ⊕ Fin 0 where
  toFun := inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv := by rintro (i|i); rfl; exact i.elim0

def pad (t : ℕ) (a : K ≃ Fin s ⊕ Fin r) :
    CartanQ.Axis (Fin t) K ≃ Axes t s r (Fin 0) where
  toFun := Sum.map id (inl ∘ a)
  invFun := Sum.map id (Sum.elim a.symm Fin.elim0)
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro (i|(i|i)); rfl; simp; exact i.elim0

def toggle (t : ℕ) (K : Type) : SignedPerm (CartanQ.Axis (Fin t) K) :=
  blocks (alternate (Fin t),1)

def embed (t : ℕ) (a : K ≃ Fin s ⊕ Fin r) :
    SignedPerm (CartanQ.Axis (Fin t) K) ≃* SignedPerm (Axes t s r (Fin 0)) :=
  (MulAut.conj (toggle t K)).trans (signedCongr (pad t a))

theorem toggle_blocks (g : Paired.H (Fin t)) (w : SignedPerm K) :
    MulAut.conj (toggle t K) (blocks ((reorder (Fin t) g).val,w)) = blocks (g.val,w) := by
  rw [MulAut.conj_apply,toggle,← map_inv,← map_mul,← map_mul]
  change blocks ((reorder (Fin t) (reorder (Fin t) g)).val,1 * w * 1⁻¹) = _
  rw [reorder_twice,inv_one,one_mul,mul_one]

theorem relabel (a : K ≃ Fin s ⊕ Fin r) (g : Paired.H (Fin t)) (w : SignedPerm K) :
    embed t a (blocks ((reorder _ g).val,w)) =
      blocks (g.val,blocks (rename a w,1)) := by
  change rename (pad t a) (MulAut.conj _ _) = _
  rw [toggle_blocks]
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j|j,rfl⟩ := (pad t a).surjective i
    · rw [rename_perm]; rfl
    · rw [rename_perm]
      change inr (inl (a (w.π j))) = inr (inl ((rename a w).π (a j)))
      rw [rename_perm]
  · obtain ⟨j|j,rfl⟩ := (pad t a).surjective i
    · rw [rename_sign]; rfl
    · rw [rename_sign]
      exact (rename_sign a w j).symm
end Q

end BMSZ.Counting.RealMatrix.Standard
