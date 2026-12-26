import CombUnipotent.Specht.BiCharacter

/-! # Orthogonality of different sets of negative coordinates -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {I J K L M G : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [Group G] [Finite G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : I ⊕ J ≃ K) (a : L ⊕ M ≃ K)
  (ρ : Representation ℂ (Perm I × Perm J) V) (σ : Representation ℂ (Perm L × Perm M) W)

theorem mean_cancel (f : G → ℂ) (y : G) (h : ∀ x, f (x*y) = -f x) : mean f = 0 := by
  let := Fintype.ofFinite G
  have he : mean (fun x ↦ -f x) = mean f :=
    mean_equiv (Equiv.mulRight y) (fun x ↦ (h x).symm)
  rw [mean_eq,mean_eq,sum_neg_distrib,mul_neg] at he
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul,mul_zero,mean_eq]
  exact neg_eq_iff_add_eq_zero.mp he

theorem kill (φ : G →* SignedPerm K) (m : Colors K (Fintype.card J))
    (f : G → ℂ) (y : G) (hy : (φ y).π = 1)
    (hf : ∀ x, phase m.val (φ y) * f (x*y) = -f x) :
    mean (fun x ↦ atColor e ρ m (φ x) * f x) = 0 := by
  apply mean_cancel _ y
  intro x
  rw [map_mul,at_sign _ _ _ _ _ hy,mul_assoc,hf,mul_neg]

omit [Fintype I] in
theorem promote_change (x y : SignedPerm I × SignedPerm J)
    (hy : y.1.π = 1 ∧ y.2.π = 1) :
    (promote ρ).character (x*y)⁻¹ = parity y.2 * (promote ρ).character x⁻¹ := by
  simp only [promote_char,mul_inv_rev,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,
    mul_perm,inv_perm,hy.1,hy.2,inv_one,one_mul,map_mul,parity_inv,mul_assoc]

def cross (m : Colors K (Fintype.card M)) : ℂ :=
  mean fun x ↦ atColor a σ m (block e x) * (promote ρ).character x⁻¹

theorem cross_zero (m : Colors K (Fintype.card M)) (hm : m.val ≠ coloring e) :
    cross e a ρ σ m = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  let d := SignedPerm.flip i
  obtain ⟨y,hy⟩ := (block_range e d).mpr (by intro j; rfl)
  have hp : (block e y).π = 1 := by rw [hy]; rfl
  refine kill a σ (block e) m (fun x ↦ (promote ρ).character x⁻¹) y hp ?_
  intro x
  rw [promote_change ρ x y (block_identity e hp),← phase_block e,hy]
  unfold d
  rw [phase_flip,phase_flip]
  cases h₁ : m.val i <;> cases h₂ : coloring e i <;> simp [h₁,h₂] at hi ⊢

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem bi_cross :
    (finrank ℂ ((bi e ρ).IntertwiningMap (bi a σ)) : ℂ) = ∑ m, cross e a ρ σ m := by
  unfold bi
  rw [coind_hom,mean_hom]
  change mean (fun x ↦ (bi a σ).character (block e x) * (promote ρ).character x⁻¹) = _
  simp only [bi_character,sum_mul]
  rw [mean_sum]; rfl

theorem different_weight (hne : Fintype.card J ≠ Fintype.card M) :
    finrank ℂ ((bi e ρ).IntertwiningMap (bi a σ)) = 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [bi_cross,Nat.cast_zero]
  apply sum_eq_zero
  intro m _
  exact cross_zero _ _ _ _ m (fun h ↦ hne
    ((weight_coloring e).symm.trans ((congrArg weight h).symm.trans m.prop)))

end BMSZ.Counting.Wreath
