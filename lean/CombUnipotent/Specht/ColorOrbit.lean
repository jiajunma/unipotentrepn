import CombUnipotent.Specht.SignedFrames

/-! # Orbit and stabilizer for a choice of negative letters -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Sum
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def weight (m : K → Bool) : ℕ := Fintype.card {k // m k}
abbrev Colors (K : Type) [Fintype K] (r : ℕ) := {m : K → Bool // weight m = r}

theorem weight_permute (m : K → Bool) (p : Perm K) :
    weight (m ∘ p) = weight m :=
  Fintype.card_congr (p.subtypeEquiv fun _ ↦ Iff.rfl)

variable (e : I ⊕ J ≃ K)

omit [Fintype I] in
theorem weight_coloring : weight (coloring e) = Fintype.card J :=
  (Fintype.card_congr (rightSet e)).symm

theorem frame_exists {m : K → Bool} (hm : weight m = Fintype.card J)
    (h : Fintype.card I + Fintype.card J = Fintype.card K) :
    ∃ a : I ⊕ J ≃ K, coloring a = m := by
  let r : J ≃ {k // m k} := Fintype.equivOfCardEq hm.symm
  let l : I ≃ {k // ¬ m k} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,← weight,hm,← h,Nat.add_sub_cancel])
  let a := (sumCongr l r).trans ((sumComm _ _).trans (sumCompl (fun k ↦ m k = true)))
  refine ⟨a,funext fun k ↦ ?_⟩
  obtain ⟨i|j,rfl⟩ := a.surjective k
  · rw [coloring_apply]
    exact (Bool.eq_false_iff.mpr (l i).property).symm
  · rw [coloring_apply]
    exact (r j).property.symm

def move (m : Colors K (Fintype.card J)) : Perm K :=
  e.symm.trans (frame_exists (I := I) m.prop
    ((Fintype.card_sum (α := I) (β := J)).symm.trans (Fintype.card_congr e))).choose

theorem moved (m : Colors K (Fintype.card J)) :
    coloring e ∘ (move e m).symm = m.val := by
  unfold move
  have hh := (frame_exists (I := I) m.prop
    ((Fintype.card_sum (α := I) (β := J)).symm.trans (Fintype.card_congr e))).choose_spec
  refine Eq.trans ?_ hh
  ext k
  simp [coloring]

omit [Fintype I] in
def ofPerm (g : SignedPerm K) : Colors K (Fintype.card J) :=
  ⟨coloring e ∘ g.π.symm,(weight_permute _ _).trans (weight_coloring e)⟩

theorem moved_block (m : Colors K (Fintype.card J)) (x : SignedPerm I × SignedPerm J) :
    ofPerm e (permute (move e m) * block e x) = m := by
  apply Subtype.ext
  refine Eq.trans ?_ (moved e m)
  funext i
  exact (fixes_symm _ _).mpr (block_fixes e x) ((move e m).symm i)

/-- A permutation of the letters taking the distinguished coloring to
its translate, followed by a unique signed block element. -/
def signedOrbit : (Colors K (Fintype.card J) × (SignedPerm I × SignedPerm J)) ≃
    SignedPerm K :=
  Equiv.ofBijective (fun p ↦ permute (move e p.1) * block e p.2) (by
    constructor
    · rintro ⟨m,x⟩ ⟨n,y⟩ he
      have hm := congrArg (ofPerm e) he
      simp only [moved_block] at hm
      subst n
      exact Prod.ext rfl (block_inj e (mul_left_cancel he))
    · intro g
      let m := ofPerm e g
      have hm : coloring e ∘ (move e m).symm = coloring e ∘ g.π.symm := moved e m
      have he : Fixes (coloring e) ((permute (move e m))⁻¹ * g).π := by
        intro i
        simpa [Function.comp_apply] using congrFun hm (g.π i)
      obtain ⟨x,hx⟩ := (block_range _ _).mpr he
      exact ⟨(m,x),by dsimp only; rw [hx,mul_inv_cancel_left]⟩)

include e in
theorem orbit_card : Nat.card (SignedPerm K) =
    Nat.card (Colors K (Fintype.card J)) * Nat.card (SignedPerm I × SignedPerm J) := by
  rw [← Nat.card_congr (signedOrbit e),Nat.card_prod]

end BMSZ.Counting.Wreath
