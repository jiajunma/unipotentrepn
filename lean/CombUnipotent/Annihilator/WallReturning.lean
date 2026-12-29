import CombUnipotent.Annihilator.BackStabilizer

/-! # Returning weights for translation out of a wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Tensors
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {Y : HighestLabels B I}

theorem returning [Fintype R.weyl] (T : Tensors Q) (c : Central R) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val)) :
    ∃ f : T.F, ∃ l : List Q.Q,
      (↑l : Multiset Q.Q) = (T.weights f).filter
        (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam + p.val)) ∧ p-q ∈ l ∧
      ∀ β ∈ l, ∃ w : R.weyl, w.val (lam+p.val) = lam+q.val+β.val ∧
        w.val (lam+q.val) = lam+q.val := by
  obtain ⟨f, hf, hb⟩ := R.extreme_bound T (p-q)
  let s := (T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam + p.val))
  refine ⟨f, s.toList, Multiset.coe_toList _, ?_, ?_⟩
  · apply Multiset.mem_toList.mpr
    exact Multiset.mem_filter.mpr
      ⟨Multiset.count_pos.mp (by rw [hf]; exact Nat.one_pos), by simp [add_assoc]⟩
  intro β hβ
  obtain ⟨hx, he⟩ := Multiset.mem_filter.mp (Multiset.mem_toList.mp hβ)
  obtain ⟨w, hw⟩ := (R.centre_orbits c _ _).mp he.symm
  refine ⟨w, hw, ?_⟩
  obtain ⟨hm, hle⟩ := hb β hx
  have hδ : (p-q : Q.Q).val = (lam + p.val) - (lam + q.val) := by
    rw [add_sub_add_left_eq_sub]
    rfl
  have hβ' : β.val = w.val (lam+p.val) - (lam+q.val) := by
    rw [hw, add_sub_cancel_left]
  rw [hδ, hβ'] at hm hle
  have hi : (lam+q.val) - (lam+p.val) ∈ R.weightGroup := by
    rw [add_sub_add_left_eq_sub]
    exact Q.integral (q-p).prop
  exact R.back_fixes hi hr hdp hd w hm hle

end BMSZ.Counting.Continuation.AV.Tensors
