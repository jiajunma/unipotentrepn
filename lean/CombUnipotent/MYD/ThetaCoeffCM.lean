import CombUnipotent.MYD.ThetaCoeffCut

/-! # Coefficients of (9.32) in C and the metaplectic case

The integer j is the exponent computed on the original source. Keeping
it explicit covers both choices of metaplectic marking.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {γ : RootType} {E F : ILS} {j : ℤ} {δ : ℕ} {xs : DualPart}

/-- Undo the character on the whole target before dropping its first pair. -/
def CMMarks (j : ℤ) (E F : ILS) : Prop :=
  CutMarks E (F.charTwistCM j).tail

/-- In a C or M target, shape fixes the first pair including its marks. -/
theorem cm_target_head (hm : γ = .C ∨ γ = .M)
    (hf : Typed (ordinary γ) F) (ht : HasShape F.unmark xs) (j : ℤ) :
    Augment.double (hd F.unmark) = (diagonal xs,diagonal xs) ∧
    mark (F.charTwistCM j) = intPair (hd F.unmark) := by
  have hu : oddFree (ordinary γ) = false := by rcases hm with rfl|rfl <;> rfl
  have h₁ : first (cols F.unmark) = first xs := ht 0
  have h₂ : second (cols F.unmark) = second xs := ht 1
  rw [first_cols,rows_split F.unmark] at h₁
  rw [second_cols] at h₂
  have he := hf.signed.head
  simp only [RowOK,hu,Bool.false_eq_true,ite_false] at he
  constructor
  · simp only [Augment.double,diagonal,Prod.ext_iff]; omega
  · have hs : ordinary γ = .C ∨ ordinary γ = .M := by rcases hm with rfl|rfl <;> decide
    have hh := (hf.charTwistCM hs j).head.2.resolve_left (by simp [free,hu])
    rw [← unmark_T F j,← abs_mark,int_abs hh]

theorem cm_term_coeff (hm : γ = .C ∨ γ = .M)
    (hf : Typed (ordinary γ) F) (ht : HasShape F.unmark xs) (E : ILS) (j : ℤ) (a : Signs) :
    linearT j (Augment.marked (ordinary γ) (diagonal xs,diagonal xs)
      (linearTruncate (intPair a) (generator E))) F.marked =
      if CutTail a E.unmark F.unmark ∧ CMMarks j E F then 1 else 0 := by
  have hu : ILS.unmark (F.charTwistCM j).tail = F.unmark.tail := by
    rw [unmark_tail,unmark_T]
  obtain ⟨hd',hm'⟩ := cm_target_head hm hf ht j
  simp only [CMMarks,← cut_tail_iff (F := F) hu,truncate_generator]
  split
  · next hc =>
    rw [← hd',Augment.marked_generator hf.signed.head,T_generator,generator]
    simp only [and_iff_right hc]
    have h : (ILS.charTwistCM (intPair (hd F.unmark) :: E.truncate (intPair a)) j).marked =
        F.marked ↔ (E.truncate (intPair a)).marked = ILS.marked (F.charTwistCM j).tail := by
      rw [marked_T_iff,mark_tail_iff,hm']
      exact and_iff_right rfl
    split
    · next he => rw [h.mpr he,Finsupp.single_eq_same]
    · next hn => exact Finsupp.single_eq_of_ne fun he ↦ hn (h.mp he.symm)
  · next hn =>
    rw [map_zero,map_zero,ite_eq_right (fun hh ↦ hn hh.1)]
    rfl

/-- The coefficient of a prescribed marked target is one precisely for
signed descent with compatible marks. All other coefficients are zero. -/
theorem cm_coeff (hm : γ = .C ∨ γ = .M) (hp : xs.SortedGE)
    (hf : Typed (ordinary γ) F) (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail))
    (ht : HasShape F.unmark xs) (j : ℤ) :
    cm γ j δ (diagonal xs) (generator E) F.marked =
      if Descends F.unmark E.unmark ∧ CMMarks j E F then 1 else 0 := by
  have hc (i : ℕ) (hi : i ∈ Finset.range (δ+1)) :
      linearT j (Augment.marked (ordinary γ) (diagonal xs,diagonal xs)
        (linearTruncate (i, (δ : ℤ)-i) (generator E))) F.marked =
        if CutTail (i,δ-i) E.unmark F.unmark ∧ CMMarks j E F then 1 else 0 := by
    rw [← Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    exact cm_term_coeff hm hf ht E j (i,δ-i)
  rw [cm,LinearMap.comp_apply,LinearMap.comp_apply,split,LinearMap.sum_apply,
    map_sum,map_sum,sum_apply]
  split
  · next h =>
    let a := sig E.unmark - sig F.unmark.tail
    have ha : a.1 + a.2 = δ := split_size h.1 hp hs ht
    have hi : a.1 ∈ Finset.range (δ+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem a.1 hi,hc _ hi]
    · apply ite_eq_left
      rw [show (a.1,δ-a.1) = a from Prod.ext rfl (by dsimp only; omega)]
      exact ⟨h.1.cut,h.2⟩
    · intro i hi hn
      rw [hc i hi]
      exact ite_eq_right fun he ↦ hn (congrArg Prod.fst he.1.unique.symm)
  · next hn =>
    apply Finset.sum_eq_zero
    intro i hi
    rw [hc i hi]
    exact ite_eq_right fun he ↦ hn ⟨he.1.descends,he.2⟩

end BMSZ.Orbit.MYD.Theta
