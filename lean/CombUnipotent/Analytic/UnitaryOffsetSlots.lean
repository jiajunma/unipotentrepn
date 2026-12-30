import CombUnipotent.Analytic.UnitaryChainCounts

/-! # Signs, reversal and the two intervals of allowed coefficients -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_colour_increment (d : ℕ) (s t : Bool) :
    (colourSlots (d+1) s t).card = (colourSlots d s t).card + if slotColour s d = t then 1 else
      0 := by
  simp only [colourSlots, Finset.card_filter, Finset.sum_range_succ]

theorem uj_colour_monotone (d l : ℕ) (s t : Bool) (h : d ≤ l) :
    colourSlots d s t ⊆ colourSlots l s t := by
  intro i hi
  simp only [colourSlots, mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1.trans_le h, hi.2⟩

theorem uj_colour_partition (d : ℕ) (s : Bool) :
    (colourSlots d s true).card + (colourSlots d s false).card = d := by
  have h := Finset.card_filter_add_card_filter_not (s := range d) (p := fun i ↦ slotColour s i = true)
  simpa [colourSlots] using h

theorem uj_excess_reversal (d l : ℕ) (s t : Bool) :
    chainExcess d l s t = -chainExcess l d t s := by
  unfold chainExcess
  rw [neg_sub]

theorem uj_generator_bottom (d : ℕ) (s : Bool) (hd : 0 < d) :
    slotColour s (d-1) = if d % 2 = 0 then !s else s := by
  unfold slotColour
  split_ifs <;> first | rfl | omega

theorem uj_offsets_disjoint (d l : ℕ) (s t : Bool) :
    Disjoint (colourSlots (l-d) t s) (chainOffsets d l s t) := by
  rw [Finset.disjoint_left]
  intro k hk ha
  simp only [colourSlots, chainOffsets, mem_filter, mem_range, mem_Ico] at hk ha
  omega

theorem uj_offsets_mem (d l : ℕ) (s t : Bool) (k : ℕ) :
    k ∈ chainOffsets d l s t ↔ k < l ∧ l ≤ d+k ∧ slotColour t k = s := by
  simp only [chainOffsets, mem_filter, mem_Ico]
  rw [Nat.sub_le_iff_le_add]
  simp only [Nat.add_comm k d, and_assoc]
  exact and_left_comm

theorem uj_offsets_split (d l : ℕ) (s t : Bool) :
    colourSlots (l-d) t s ∪ chainOffsets d l s t = colourSlots l t s := by
  ext k
  simp only [colourSlots, chainOffsets, mem_union, mem_filter, mem_range, mem_Ico]
  by_cases h : slotColour t k = s <;> simp [h] <;> omega

theorem uj_reverse_generator (d k : ℕ) (s : Bool) (hk : k < d) :
    slotColour (slotColour s (d-1)) k = slotColour s (d-1-k) := by
  unfold slotColour
  split_ifs <;> first | omega | rfl | exact Bool.not_not _

theorem uj_slot_compose (s : Bool) (i j : ℕ) :
    slotColour (slotColour s i) j = slotColour s (i+j) := by
  unfold slotColour
  split_ifs <;> first | omega | rfl | exact Bool.not_not _

theorem uj_slot_opposite (s : Bool) (i : ℕ) :
    slotColour (!s) i = !(slotColour s i) := by
  unfold slotColour
  split <;> simp

theorem uj_colour_symmetric (d : ℕ) (s t : Bool) :
    colourSlots d s t = colourSlots d t s := by
  ext k
  simp only [colourSlots, Finset.mem_filter]
  by_cases h : k % 2 = 0 <;> cases s <;> cases t <;> simp [slotColour, h]

end BMSZ.Counting.Analytic
