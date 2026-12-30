import CombUnipotent.Analytic.UnitaryOffsetSlots

/-! # The cardinalities of graded coefficients -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_bottom_slot_iff (d l : ℕ) (s t : Bool) (k : ℕ) (hk : k < l) :
    k ∈ chainOffsets d l s t ↔ l-1-k < d ∧ slotColour (slotColour t (l-1)) (l-1-k) = s := by
  rw [uj_offsets_mem, uj_reverse_generator l (l-1-k) t (by omega)]
  rw [show l-1-(l-1-k) = k by omega]
  have h : l-1-k < d ↔ l ≤ d+k := by omega
  simp [h,hk]

theorem uj_colour_card (d : ℕ) (s t : Bool) :
    (colourSlots d s t).card = ((d + (if s = t then 1 else 0)) / 2) := by
  induction d with
  | zero => cases s <;> cases t <;> simp [colourSlots]
  | succ d ih =>
    rw [uj_colour_increment, ih]
    unfold slotColour
    cases s <;> cases t <;> simp <;> split_ifs <;> omega

theorem uj_equal_length_excess (d : ℕ) (s t : Bool) :
    chainExcess d d s t = 0 := by
  have he (u v : Bool) : chainOffsets d d u v = colourSlots d v u := by
    ext k
    rw [uj_offsets_mem]
    simp [colourSlots]
  unfold chainExcess
  rw [he, he, uj_colour_symmetric d s t, sub_self]

theorem uj_full_target (d l : ℕ) (s t : Bool) (hl : l ≤ d) :
    chainOffsets d l s t = colourSlots l t s := by
  ext k
  rw [uj_offsets_mem]
  simp only [colourSlots, Finset.mem_filter, Finset.mem_range]
  have h : l ≤ d + k := by omega
  simp [h]

theorem uj_offgrade_disjoint (d l : ℕ) (s t : Bool) :
    Disjoint (chainOffsets d l s t) (chainOffsets d l (!s) t) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  have h := (uj_offsets_mem d l s t k).mp hk
  have h' := (uj_offsets_mem d l (!s) t k).mp hk'
  have bad := h.2.2.symm.trans h'.2.2
  cases s <;> contradiction

theorem uj_offgrade_union (d l : ℕ) (s t : Bool) :
    chainOffsets d l s t ∪ chainOffsets d l (!s) t = Finset.Ico (l-d) l := by
  ext k
  rw [Finset.mem_union, uj_offsets_mem, uj_offsets_mem, Finset.mem_Ico]
  cases h : slotColour t k <;> cases s <;> simp <;> omega

theorem uj_offset_card (d l : ℕ) (s t : Bool) :
    (colourSlots (l-d) t s).card + (chainOffsets d l s t).card = (colourSlots l t s).card := by
  rw [← Finset.card_union_of_disjoint (uj_offsets_disjoint d l s t), uj_offsets_split]

theorem uj_offset_upper (d l : ℕ) (s t : Bool) :
    (chainOffsets d l s t).card ≤ min d l := by
  have h := Finset.card_le_card (Finset.filter_subset (fun k ↦ slotColour t k = s) (Finset.Ico (l-d) l))
  unfold chainOffsets
  rw [Nat.card_Ico] at h
  omega

theorem uj_reverse_colours (d : ℕ) (s t : Bool) :
    (colourSlots d (slotColour s (d-1)) t).card = (colourSlots d s t).card := by
  apply Finset.card_bij (fun k _ ↦ d-1-k)
  · intro k hk
    simp only [colourSlots,Finset.mem_filter,Finset.mem_range] at hk ⊢
    exact ⟨by omega,(uj_reverse_generator d k s hk.1).symm.trans hk.2⟩
  · intro k hk j hj he
    simp only [colourSlots,Finset.mem_filter,Finset.mem_range] at hk hj
    omega
  · intro k hk
    simp only [colourSlots,Finset.mem_filter,Finset.mem_range] at hk
    refine ⟨d-1-k,?_,by omega⟩
    simp only [colourSlots,Finset.mem_filter,Finset.mem_range]
    rw [uj_reverse_generator d (d-1-k) s (by omega),show d-1-(d-1-k)=k by omega]
    exact ⟨by omega,hk.2⟩

end BMSZ.Counting.Analytic
