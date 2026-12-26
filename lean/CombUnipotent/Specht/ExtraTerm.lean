import CombUnipotent.Specht.ExtraColors

/-! # Coset terms for extending a surviving color across the new block -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum
variable {I J K L Z : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z]
  (e : I ⊕ J ≃ K) (d : J ⊕ Z ≃ L)

theorem fixed_move (m : Colors K (Fintype.card J)) (g : SignedPerm K)
    (h : Fixes m.val g.π) :
    ∃ x, permute (move e m) * block e x = g * permute (move e m) := by
  let a := permute (move e m)
  have he : Fixes (coloring e) (a⁻¹*g*a).π := by
    intro k
    have hm := h (move e m k)
    rw [← moved e m] at hm
    simp only [Function.comp_apply,symm_apply_apply] at hm
    exact hm
  obtain ⟨x,hx⟩ := (block_range e _).mpr he
  exact ⟨x,by change a * _ = g*a; rw [hx,← mul_assoc,mul_inv_cancel_left]⟩

theorem extra_move (m : Colors K (Fintype.card J)) :
    coloring (extra e d) ∘ (blocks (permute (move e m),(1 : SignedPerm Z))).π.symm =
    (extendColor d m).val := by
  rw [extra_coloring]
  funext k
  cases k with
  | inl i => exact congrFun (moved e m) i
  | inr z => rfl

omit [Fintype L] [Fintype Z] in
theorem at_fixed {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm I × Perm J) V)
    (m : Colors K (Fintype.card J)) (g : SignedPerm K)
    (x : SignedPerm I × SignedPerm J)
    (hx : permute (move e m) * block e x = g * permute (move e m)) :
    atColor e ρ m g = parity x.2 * ρ.character (x.1.π,x.2.π) := by
  rw [atColor,term_eval _ _ (block_inj e) _ _ _ hx,promote_char]

theorem extra_fixed {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm I × Perm L) V)
    (m : Colors K (Fintype.card J)) (g : SignedPerm K) (y : SignedPerm Z)
    (x : SignedPerm I × SignedPerm J)
    (hx : permute (move e m) * block e x = g * permute (move e m)) :
    atColor (extra e d) ρ (extendColor d m) (blocks (g,y)) =
      parity x.2 * parity y * ρ.character (x.1.π,permBlock d (x.2.π,y.π)) := by
  have hh : blocks (permute (move e m),(1 : SignedPerm Z)) *
      block (extra e d) (x.1,block d (x.2,y)) =
      blocks (g,y) * blocks (permute (move e m),1) := by
    rw [extra_block,← map_mul,← map_mul]
    simp [Prod.mk_mul_mk,hx]
  rw [at_rep _ _ _ _ _ (extra_move e d m),term_eval _ _ (block_inj _) _ _ _ hh,
    promote_char]
  simp only [parity_block,perm_block]

theorem extra_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm I × Perm L) V)
    (m : Colors K (Fintype.card J)) (g : SignedPerm K) (y : SignedPerm Z)
    (h : ¬ Fixes m.val g.π) :
    atColor (extra e d) ρ (extendColor d m) (blocks (g,y)) = 0 :=
  at_support _ _ _ _ fun h' ↦ h (fun i ↦ h' (inl i))

end BMSZ.Counting.Wreath
