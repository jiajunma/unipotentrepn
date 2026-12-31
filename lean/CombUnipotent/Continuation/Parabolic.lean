import CombUnipotent.Continuation.Transport

/-! # The actions of the two parabolic sums on vectors and coordinates -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {J : Type} (r : J → G) (ρ : Representation ℂ G V)
  {x : V} {S : Set J}

theorem fix_vector (h : ∀ j ∈ S, ρ (r j) x = x) {g : G} (hg : g ∈ parabolic r S) :
    ρ g x = x := by
  refine Subgroup.closure_induction (motive := fun g _ ↦ ρ g x = x) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  · simp
  · intro a b _ _ ha hb
    rw [map_mul,mul_apply_eq_comp,hb,ha]
  · intro a _ ha
    rw [← ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    exact ha.symm

theorem fix_form (f : V →ₗ[ℂ] ℂ) (h : ∀ j ∈ S, ∀ y, f (ρ (r j) y) = f y)
    {g : G} (hg : g ∈ parabolic r S) : ∀ y, f (ρ g y) = f y := by
  refine Subgroup.closure_induction (motive := fun g _ ↦ ∀ y, f (ρ g y) = f y) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  · simp
  · intro a b _ _ ha hb y
    rw [map_mul,mul_apply_eq_comp,ha,hb]
  · intro a _ ha y
    rw [← ha (ρ a⁻¹ y),← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl

variable [Finite G] (K : Subgroup G)

theorem par_left (k : K) (x : V) :
    ρ k.val (parSum ρ K x) = parSum ρ K x := by
  let := Fintype.ofFinite K
  rw [par_apply,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun s ↦ ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  rfl

theorem par_right (k : K) (x : V) :
    parSum ρ K (ρ k.val x) = parSum ρ K x := by
  let := Fintype.ofFinite K
  rw [par_apply,par_apply]
  refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun s ↦ ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  rfl

theorem par_fixed (h : ∀ j ∈ S, ρ (r j) x = x) :
    parSum ρ (parabolic r S) x = (Nat.card (parabolic r S) : ℂ) • x := by
  let := Fintype.ofFinite (parabolic r S)
  rw [par_apply,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul,← card_univ,← sum_const]
  exact sum_congr rfl fun g _ ↦ fix_vector r ρ h g.prop

theorem par_coord (f : V →ₗ[ℂ] ℂ) (h : ∀ j ∈ S, ∀ y, f (ρ (r j) y) = f y) (v : V) :
    f (parSum ρ (parabolic r S) v) = (Nat.card (parabolic r S) : ℂ) * f v := by
  let := Fintype.ofFinite (parabolic r S)
  rw [par_apply,map_sum,Nat.card_eq_fintype_card,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_congr rfl fun g _ ↦ fix_form r ρ f h g.prop v

end BMSZ.Counting.Continuation
