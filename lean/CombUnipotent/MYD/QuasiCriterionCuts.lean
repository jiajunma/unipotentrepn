import CombUnipotent.MYD.TailBranches
import CombUnipotent.MYD.FixedForm

/-! # How many terms survive the two truncations of an orthogonal cycle? -/

namespace ACResult
variable {L R : ACResult} {a b : ℤ} {e : Fin 2}

/-- The size of the next symplectic or metaplectic cycle at a positive tie. -/
def cutCount (L : ACResult) := L.truncPlus.length + L.truncMinus.length

theorem cutCount_perm (h : L.Perm R) : L.cutCount = R.cutCount :=
  congrArg₂ Nat.add (h.filterMap _).length_eq (h.filterMap _).length_eq

theorem cutCount_append (L R : ACResult) : (L ++ R).cutCount = L.cutCount + R.cutCount := by
  simp only [cutCount,truncPlus,truncMinus,List.filterMap_append,List.length_append]
  omega

theorem cutCount_le (L : ACResult) : L.cutCount ≤ 2 * L.length := by
  have hp : L.truncPlus.length ≤ L.length := List.length_filterMap_le _ _
  have hm : L.truncMinus.length ≤ L.length := List.length_filterMap_le _ _
  rw [cutCount]
  omega

private theorem cutCount_fixed (h : ∀ r ∈ L, r.2.head? = some (a,b)) :
    L.cutCount = ((if 1 ≤ a then 1 else 0) + (if 1 ≤ b then 1 else 0)) * L.length := by
  induction L with
  | nil => simp [cutCount,truncPlus,truncMinus]
  | cons r L ih =>
    obtain ⟨rest,hr⟩ := head_some_to_cons _ _ _ h r List.mem_cons_self
    rw [show r :: L = [r] ++ L from rfl,cutCount_append,
      ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)),List.length_append,
      Nat.mul_add,List.length_singleton,mul_one]
    congr 1
    simp only [cutCount,truncPlus,truncMinus,hr,List.filterMap_cons,List.filterMap_nil]
    split_ifs <;> rfl

theorem family_length (L : ACResult) (e : Fin 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (L.family a b e).length = L.length := by
  rw [family,ite_eq_left ⟨ha,hb⟩]
  split <;> simp [twistBD,augment]

theorem family_length_le (L : ACResult) (a b : ℤ) (e : Fin 2) :
    (L.family a b e).length ≤ L.length := by
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · exact (family_length _ _ h.1 h.2).le
  · simp [family,h]

theorem cutCount_family (L : ACResult) (a b : ℤ) (e : Fin 2) :
    (L.family a b e).cutCount =
      ((if 1 ≤ a then 1 else 0) + (if 1 ≤ (if e = 1 then -b else b) then 1 else 0)) *
      (L.family a b e).length :=
  cutCount_fixed (fun r hr ↦ (family_head L a b e r hr).2.2)

theorem cutCount_family_le (L : ACResult) (e : Fin 2) (hh : a + b = 1) :
    (L.family a b e).cutCount ≤ (L.family a b e).length := by
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · rw [cutCount_family]
    split_ifs <;> omega
  · simp [family,h,cutCount,truncPlus,truncMinus]

theorem cutCount_family_pos (L : ACResult) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (L.family a b 0).cutCount = 2 * (L.family a b 0).length := by
  rw [cutCount_family,ite_eq_left ha,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),
    ite_eq_left hb]

theorem cutCount_family_one (L : ACResult) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a + b = 1) :
    (L.family a b 0).cutCount = (L.family a b 0).length := by
  rw [cutCount_family,ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)]
  split_ifs <;> omega

open scoped Classical

/-- The integral support counts exactly the surviving terms. -/
theorem support_card_eq_length (h : L.IsMultiplicityFree) :
    L.realize.support.card = L.length := by
  have he : L.realize.support = L.marks.toFinset := by
    ext x
    rw [mem_realize h.1,List.mem_toFinset,marks,List.mem_map]
  rw [he,List.toFinset_card_of_nodup (marks_nodup h),marks,List.length_map]

/-- Forgetting the markings does not change the number of support points. -/
theorem signed_card_eq_length (h : L.IsMultiplicityFree) :
    (L.realize.support.image ILS.MarkedPoint.forget).card = L.length := by
  rw [Finset.card_image_iff.mpr (support_inj h),support_card_eq_length h]

end ACResult

namespace PBP
open ACResult
variable {τ : PBP} {L : ACResult}

theorem standardCycle_length (τ : PBP) (L : ACResult) (e : Fin 2) (n : ℕ) :
    (τ.standardCycle L e n).length = L.length := by
  have hp : 0 ≤ τ.paperTailSignature.1 ∧ 0 ≤ τ.paperTailSignature.2 := by
    rw [← τ.tailExp_cast]; exact ⟨by omega,by omega⟩
  rw [standardCycle,family_length _ _ hp.1 hp.2]
  simp [intermediate,pre]

theorem split_length_le (τ : PBP) (L : ACResult) :
    (τ.plusCycle L ++ τ.minusCycle L).length ≤ L.cutCount := by
  rw [plusCycle,minusCycle,List.length_append,cutCount]
  refine Nat.add_le_add ((family_length_le ..).trans ?_) ((family_length_le ..).trans ?_)
  all_goals simp [intermediate]

theorem split_length (τ : PBP) (L : ACResult) (ha : 1 ≤ τ.paperTailSignature.1)
    (hb : 1 ≤ τ.paperTailSignature.2) :
    (τ.plusCycle L ++ τ.minusCycle L).length = L.cutCount := by
  rw [plusCycle,minusCycle,List.length_append,cutCount,
    family_length _ _ (by omega) (by omega),family_length _ _ (by omega) (by omega)]
  simp [intermediate]

theorem split_cutCount_le (τ : PBP) (L : ACResult)
    (hh : τ.paperTailSignature.1 + τ.paperTailSignature.2 = 2) :
    (τ.plusCycle L ++ τ.minusCycle L).cutCount ≤ (τ.plusCycle L ++ τ.minusCycle L).length := by
  rw [plusCycle,minusCycle,cutCount_append,List.length_append]
  exact Nat.add_le_add (cutCount_family_le _ _ (by omega)) (cutCount_family_le _ _ (by omega))

theorem split_cutCount (τ : PBP) (L : ACResult) (he : τ.epsilon = 0)
    (ha : τ.paperTailSignature.1 = τ.paperTailSignature.2)
    (hb : 1 ≤ τ.paperTailSignature.2) :
    (τ.plusCycle L ++ τ.minusCycle L).cutCount =
    (if τ.paperTailSignature.2 = 1 then 1 else 2) * (τ.plusCycle L ++ τ.minusCycle L).length := by
  rw [plusCycle,minusCycle,he,cutCount_append,List.length_append]
  split
  · rw [cutCount_family_one _ (by omega) (by omega) (by omega),
      cutCount_family_one _ (by omega) (by omega) (by omega),one_mul]
  · rw [cutCount_family_pos _ (by omega) (by omega),cutCount_family_pos _ (by omega) (by omega),
      Nat.mul_add]

end PBP
