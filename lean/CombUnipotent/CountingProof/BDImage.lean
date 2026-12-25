import CombUnipotent.CountingProof.BDDescent

/-! # Counting (10.8) and Proposition 10.9 in types B and D -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}

theorem doubleMap_snd (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w)
    (s : ColumnD ((x-y)/2)) :
    (doubleMap h hw t).2 = s ↔
      tailClass (undoHead h hw t).val = tailClass s.val ∧
        (undoHead h hw t).val.tailExp = s.val.tailExp := by
  let a := undoHead h hw t
  have ht := bd_tail h a.property
  have hs := column_hasTail s
  constructor
  · intro he
    have hp := doubleMap_tail h hw t
    rw [bdDescend_tail h hw,he] at hp
    obtain ⟨ha,hb⟩ := (ht.perm_iff hs).mp hp
    have hu : a.val.tailExp = s.val.tailExp := by rw [PBP.tailExp,PBP.tailExp,ha]
    exact ⟨ht.same_class hs hb hu,hu⟩
  · rintro ⟨hc,hu⟩
    exact tailColumn_eq ht
      (bd_numbers h (Finset.notMem_erase _ _) a.property a.val.isDescent_descended
        a.val.descended.isDescent_descended).1 s (ht.perm_of_class hs hc hu)

theorem doubleMap_inj (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) :
    Function.Injective (doubleMap h hw) := by
  intro t s he
  apply (undoHead h hw).injective
  apply Subtype.ext
  have ht := (doubleMap_snd h hw t _).mp (congrArg Prod.snd he)
  have hs := (doubleMap_snd h hw s _).mp rfl
  have hd : (undoHead h hw t).val.descended.descended =
      (undoHead h hw s).val.descended.descended := by
    rw [← doubleMap_first,← doubleMap_first,he]
  exact record_injective h (undoHead h hw t).property (undoHead h hw s).property
    (ht.1.trans hs.1.symm) (by simp only [record,ht.2,hs.2,hd])

theorem doubleMap_condition (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (r : BD dp b w.descendCM)
    (s : ColumnD ((x-y)/2)) (he : y = first dp) :
    (∃ z, r.val.selectedSymbol = some z ∧ s.val.BalancedImage z) ↔
      tailClass r.val = .DD ∨
        (tailClass r.val = .RC ∧ HasSC (tailClass s.val) s.val.tailExp) := by
  cases dp with
  | nil => exact (h.tail.head_pos.ne' he).elim
  | cons z ds =>
    rw [bdDescend_symbol (bd_rest h) (h.double_selection hw) r,
      bdDescend_class (bd_rest h) (h.double_selection hw) r]
    exact balanced_iff (column_hasTail s) (bd_tail (bd_rest h) (undoHead _ _ r).property)

theorem prop_10_9 (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) :
    Function.Injective (doubleMap h hw) ∧ ∀ (r : BD dp b w.descendCM) (s : ColumnD ((x-y)/2)),
      (r,s) ∈ Set.range (doubleMap h hw) ↔
        (y = first dp → ∃ z, r.val.selectedSymbol = some z ∧ s.val.BalancedImage z) := by
  refine ⟨doubleMap_inj h hw,?_⟩
  intro r s
  have hi := record_inverse (ρ := r.val) (c := tailClass s.val) (u := s.val.tailExp)
    h (erase_mem_selections hw 0) (Finset.notMem_erase _ _)
  rw [erase_descendCM] at hi
  constructor
  · rintro ⟨t,he⟩ hy
    obtain ⟨hc,hu⟩ := (doubleMap_snd h hw t s).mp (congrArg Prod.snd he)
    have hd : (undoHead h hw t).val.descended.descended = r.val := by
      rw [← doubleMap_first,he]
    have hm := record_mem h (Finset.notMem_erase _ _)
      (mem_part.mpr ⟨(undoHead h hw t).property,hc⟩)
    rw [record,hu,hd,mem_candidates (Nat.succ_pos _)] at hm
    exact (doubleMap_condition h hw r s hy).mpr (hm.2.2 (by simp [hy]))
  · intro hc
    obtain ⟨τ,⟨ht,hk,hu,hd⟩,_⟩ := hi.mpr
      ⟨column_spec s,r.property,fun hy ↦ (doubleMap_condition h hw r s hy).mp (hc hy)⟩
    let a : BD (x :: y :: dp) b (w.erase 0) := ⟨τ,ht⟩
    refine ⟨(undoHead h hw).symm a,Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [doubleMap_first,Equiv.apply_symm_apply]
      exact hd
    · apply (doubleMap_snd h hw _ s).mpr
      rw [Equiv.apply_symm_apply]
      exact ⟨hk,hu⟩

theorem doubleMap_bijective (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (hs : first dp < y) :
    Function.Bijective (doubleMap h hw) := by
  refine ⟨(prop_10_9 h hw).1,?_⟩
  rintro ⟨r,s⟩
  exact ((prop_10_9 h hw).2 r s).mpr fun e ↦ (hs.ne' e).elim

theorem prop_10_9_signature (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (t : BD (x :: y :: dp) b w) :
    let z := second (bvCols (x :: y :: dp) (bdLabel b)) - if y = first dp then 1 else 0
    t.val.signature = combined z
      ((doubleMap h hw t).2.val.signature,(doubleMap h hw t).1.val) := by
  have hz : second (bvCols (x :: y :: dp) (bdLabel b)) -
      (if y = first dp then 1 else 0) = y-1 := by
    rw [bd_second h]
    split <;> simp
  have hu := ((doubleMap_snd h hw t _).mp rfl).2
  dsimp only
  rw [hz,doubleMap_first,← (column_tail_info _).2.2,← hu,← (undoHead_preserves h hw t).1]
  let a := undoHead h hw t
  exact (bd_numbers h (Finset.notMem_erase _ _) a.property a.val.isDescent_descended
    a.val.descended.isDescent_descended).2

end DualPart.Counting
