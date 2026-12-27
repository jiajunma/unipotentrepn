import CombUnipotent.Analysis.SphericalRootsElementary

/-! # The single wall associated to a simple restricted root -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Simple
open RootDensity Inventory Finset

variable {R : Signature} {n : ℕ} (o : Order R n) (P : Simple R)

def wall := height R + P.reflect (height R)

theorem wall_zero : P.α P.wall = 0 := by
  rw [wall,map_add,P.reflect_root,add_neg_cancel]

abbrev active := {i : Fin n // w o (P.reflect (height R)) i < 0}

theorem tally_wall (F : Forms R.rank → ℤ) :
    (∑ i, if w o (P.reflect (height R)) i < 0 then
      F (-(fun t ↦ w o (P.reflect t) i)) else 0) =
        (P.m:ℤ)*F (fun t ↦ P.α t) + (P.n:ℤ)*F (fun t ↦ 2 * P.α t) := by
  have h := Inventory.step F id P P.positive
  have h₀ : tally R (Inventory.flip R F) id = 0 :=
    sum_eq_zero fun i _ ↦ by simp [Inventory.flip,not_lt.mpr (positive_root R i).le]
  rw [h₀,zero_add] at h
  exact (o.sum_comp fun a ↦ Inventory.flip R F (fun t ↦ R.rootVal (P.reflect t) a)).trans h

theorem active_card : Fintype.card (P.active o) = P.m + P.n := by
  have h := P.tally_wall o (fun _ ↦ 1)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_one,mul_one] at h
  change Fintype.card {i : Fin n // w o (P.reflect (height R)) i < 0} = _
  rw [Fintype.card_subtype]
  exact_mod_cast h

theorem moves {i : Fin n} (hi : w o (P.reflect (height R)) i < 0) :
    w o (P.reflect (height R)) i = -w o (height R) i := by
  let F (v : Forms R.rank) : ℤ :=
    if v (P.reflect (height R)) = -v (height R) then 0 else 1
  have h := P.tally_wall o F
  have hv : F (fun t ↦ P.α t) = 0 := by simp [F,P.reflect_root]
  have hw : F (fun t ↦ 2 * P.α t) = 0 := by simp [F,P.reflect_root]
  rw [hv,hw,mul_zero,mul_zero,add_zero] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ ↦
    show (0:ℤ) ≤ (if w o (P.reflect (height R)) j < 0 then
      F (-(fun t ↦ w o (P.reflect t) j)) else 0) by unfold F; split_ifs <;> omega)).mp h i
      (mem_univ _)
  rw [ite_eq_left hi] at he
  symm
  simpa [F,P.involutive] using he

theorem values (i : Fin n) :
    w o P.wall i = if w o (P.reflect (height R)) i < 0 then 0
      else w o (height R) i + w o (P.reflect (height R)) i := by
  have he : w o P.wall i = w o (height R) i + w o (P.reflect (height R)) i :=
    (R.rootLin (o i)).map_add _ _
  rw [he]
  split
  · rename_i hi
    rw [P.moves o hi,add_neg_cancel]
  rfl

theorem reflect_ne (i : Fin n) : w o (P.reflect (height R)) i ≠ 0 := by
  let F (v : Forms R.rank) : ℤ := if v (height R) = 0 then 1 else 0
  have hh := Inventory.reflect F id P
  have hs (v : Forms R.rank) : F (-v) = F v := by simp [F]
  have hz : tally R F id = 0 := sum_eq_zero fun j _ ↦ by simp [F,(positive_root R j).ne']
  simp only [hs,sub_self,mul_zero,add_zero,hz,sub_zero] at hh
  have he := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun j ↦ F (fun t ↦ R.rootVal (P.reflect t) j))
    (by intros; unfold F; split <;> omega)).mp hh (o i) (mem_univ _)
  simpa [F,w] using he

theorem off {i : Fin n} (hi : ¬w o (P.reflect (height R)) i < 0) :
    0 < w o P.wall i := by
  rw [P.values o,ite_eq_right hi]
  exact add_pos_of_pos_of_nonneg (w_pos o i) (le_of_not_gt hi)

def keep (x : Coord n) : Coord n :=
  fun i ↦ if w o (P.reflect (height R)) i < 0 then x i else 0

theorem fixed (x : Coord n) (s : ℝ) :
    dilate (w o (s • P.wall)) (P.keep o x) = P.keep o x := by
  funext i
  simp only [dilate,w_smul,P.values,keep]
  split <;> simp

theorem zero_off {x : Coord n} (hx : dilate (w o P.wall) x = x)
    (i : Fin n) (hi : ¬ w o (P.reflect (height R)) i < 0) : x i = 0 := by
  have hh : Real.exp (-w o P.wall i) * x i = 1 * x i :=
    (congrFun hx i).trans (one_mul _).symm
  exact (mul_eq_mul_right_iff.mp hh).resolve_left
    (fun h ↦ (neg_ne_zero.mpr (P.off o hi).ne') (Real.exp_injective (h.trans Real.exp_zero.symm)))

end BMSZ.Analysis.Positive.ClassicalRoots.Simple
