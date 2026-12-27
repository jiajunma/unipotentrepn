import CombUnipotent.CountingProof.SelectedTail
import CombUnipotent.MYD.TailCounts

/-! # The two independent discrepancies in Counting §10.5

The primitive pair (2,3) changes the height at which the tail is cut. In type D,
when rows two and three coincide, the endpoint test can add a second c.
All comparisons are on the actual multisets before sorting by layer.
-/

namespace PBP
variable {τ : PBP}

/-- The two printed rules below (10.7), including the empty D convention. -/
def printedTail (τ : PBP) : List DRCSymbol :=
  if τ.γ = .D then
    if τ.P.shape.colLen 0 = 0 then [.d] else τ.endpointTail
  else τ.paperTailSymbols

private theorem endpoint_head (h : τ.endpointD) :
    τ.excessD = .r :: τ.excessD.tail := by
  have hb : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := h.1
  have hr := h.2.1
  rw [hb, Nat.add_sub_cancel] at hr
  have hlen : 0 < τ.tailLen_D := by
    have := τ.P.shape.colLen_anti 0 1 (by decide)
    unfold tailLen_D
    omega
  rw [excessD, show τ.tailLen_D = τ.tailLen_D - 1 + 1 from (Nat.sub_add_cancel hlen).symm,
    List.range_succ_eq_map, List.map_cons, Nat.add_zero, hr]
  rfl

theorem endpointTail_length (τ : PBP) : τ.endpointTail.length = τ.tailLen_D := by
  have hl : τ.excessD.length = τ.tailLen_D := by simp [excessD]
  rw [endpointTail]
  split
  · rename_i h
    rw [endpoint_head h] at hl
    exact hl
  exact hl

/-- In the endpoint cases excluded by the interval test, a second c is inserted. -/
theorem endpointTail_two_c (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    τ.endpointTail.count .c = 2 := by
  have hu : τ.excessD.count .c ≤ 1 := by
    rw [count_excessD]
    exact countCol0_le_one_of_unique _ _ _ _ (τ.col_c_P 0)
  have hpos := List.count_pos_iff.mpr hc
  have hh : τ.excessD.count .c = 1 := by omega
  rw [endpoint_head he] at hh
  simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hh
  rw [endpointTail, ite_eq_left he, List.count_cons_self, hh]

theorem endpointTail_perm_iff (hd : τ.γ = .D) :
    τ.endpointTail.Perm τ.paperTailSymbols ↔ (τ.endpointD → .c ∉ τ.excessD) := by
  constructor
  · intro hp he hc
    have hh := hp.count_eq .c
    rw [endpointTail_two_c he hc] at hh
    have hn : ¬τ.correctD := fun h ↦ ((τ.correctD_iff).mp h).2 hc
    rw [paperTailSymbols, hd, ite_eq_right hn, count_excessD] at hh
    have := countCol0_le_one_of_unique _ _ (τ.Q.shape.colLen 0) τ.tailLen_D (τ.col_c_P 0)
    omega
  · intro he
    have h : τ.correctD ↔ τ.endpointD :=
      (τ.correctD_iff).trans (and_iff_left_of_imp he)
    simp [endpointTail, paperTailSymbols, hd, h]

end PBP

namespace DualPart
open PBP
variable {dp : DualPart} {w : PPSet} {γ : RootType}

/-- The number of extra symbols from using the unswapped column. -/
def cutExcess (dp : DualPart) (w : PPSet) : ℕ :=
  if 0 ∈ w then (row dp 2 - row dp 3) / 2 else 0

private theorem selected_drop (hw : w ∈ selections dp γ) (hz : 0 ∈ w)
    (ho : IsB γ ∨ γ = .D) :
    row dp 3 < row dp 2 ∧ (row dp 2 - row dp 3) % 2 = 0 := by
  have he := (mem_primitivePairs dp γ 0).mp (Finset.mem_powerset.mp hw hz)
  rcases ho with (rfl | rfl) | rfl <;> exact he

theorem cutExcess_zero (hw : w ∈ selections dp γ) (ho : IsB γ ∨ γ = .D) :
    cutExcess dp w = 0 ↔ 0 ∉ w := by
  by_cases hz : 0 ∈ w
  · have := selected_drop hw hz ho
    simp [cutExcess, hz]
    omega
  simp [cutExcess, hz]

private theorem D_parity (h : GoodParity dp .D) (i : ℕ) :
    row dp i = 0 ∨ row dp i % 2 = 1 := by
  rcases Nat.eq_zero_or_pos (row dp i) with hz | hp
  · exact .inl hz
  exact .inr (h.mod_row hp)

private theorem D_slots (t : Paintings dp .D w) :
    (t.val.P.shape.colLen 1, t.val.Q.shape.colLen 0) =
      if 0 ∈ w then ((row dp 2 + 1) / 2, (row dp 3 - 1) / 2)
      else ((row dp 3 + 1) / 2, (row dp 2 - 1) / 2) := by
  rw [t.property.2.1, t.property.2.2]
  simpa [pairHeights, oddRows, RootType.pairStart, leftSlot, rightSlot] using shapes_pair dp .D w 0

/-- The test on the actual column heights is precisely the positive tie in §10.5. -/
theorem printed_tie_D (h : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (t : Paintings dp .D w) :
    t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 := by
  have hs := D_slots t
  have h₂ := D_parity h 2
  have h₃ := D_parity h 3
  have hl := row_le dp (show 2 ≤ 3 by decide)
  split at hs
  · rename_i hz
    have := selected_drop hw hz (.inr rfl)
    simp only [Prod.mk.injEq] at hs
    omega
  simp only [Prod.mk.injEq] at hs
  omega

private theorem B_slots (hb : IsB γ) (t : Paintings dp γ w) :
    (t.val.P.shape.colLen 0, t.val.Q.shape.colLen 1) =
      if 0 ∈ w then (row dp 3 / 2, row dp 2 / 2) else (row dp 2 / 2, row dp 3 / 2) := by
  rw [t.property.2.1, t.property.2.2]
  have hs := shapes_pair dp γ w 0
  rcases hb with rfl | rfl <;>
    simpa [pairHeights, oddRows, RootType.pairStart, leftSlot, rightSlot] using hs

theorem printedTail_length_B (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (hb : IsB γ) (t : Paintings dp γ w) :
    t.val.printedTail.length = tailSizeBD dp + cutExcess dp w := by
  have he : t.val.γ ≠ .D := by rw [t.property.1]; rcases hb with rfl | rfl <;> decide
  have ht : IsB t.val.γ := t.property.1.symm ▸ hb
  rw [printedTail, ite_eq_right he, paperTailSymbols_length_B _ ht, tailLen_B,
    ← selectedTail_length_B h hb t]
  have hs := B_slots hb t
  have hl := row_le dp (show 1 ≤ 2 by decide)
  have hc : t.val.Q.shape.colLen 0 = row dp 1 / 2 := by
    rw [t.property.2.2, shapes_first_B dp hb w]
  have hk := cutB_eq hb t
  have hn : t.val.selectedTail.length = t.val.Q.shape.colLen 0 - t.val.cutB + 1 := by
    rcases ht with he | he <;> simp [selectedTail, he, slice]
  rw [hn, cutExcess]
  split
  · rename_i hz
    have := selected_drop hw hz (.inl hb)
    rw [ite_eq_left hz] at hs
    have := (Prod.mk.inj hs).1
    omega
  · rename_i hz
    rw [ite_eq_right hz] at hs
    have := (Prod.mk.inj hs).1
    omega

theorem printedTail_length_D (h : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (t : Paintings dp .D w) :
    t.val.printedTail.length = tailSizeBD dp + cutExcess dp w := by
  have hh : t.val.P.shape.colLen 0 = (row dp 1 + 1) / 2 := by
    rw [t.property.2.1, shapes_first_D]
  have hs := D_slots t
  have h₁ := D_parity h 1
  have h₂ := D_parity h 2
  have hl := row_le dp (show 1 ≤ 2 by decide)
  rw [printedTail, ite_eq_left t.property.1, tailSizeBD, cutExcess]
  by_cases hz : 0 ∈ w
  · have := selected_drop hw hz (.inr rfl)
    rw [ite_eq_left hz] at hs ⊢
    have := (Prod.mk.inj hs).2
    rw [ite_eq_right (by omega), endpointTail_length, tailLen_D]
    omega
  · rw [ite_eq_right hz] at hs ⊢
    have := (Prod.mk.inj hs).2
    split
    · rw [List.length_singleton]
      omega
    rw [endpointTail_length, tailLen_D]
    omega

/-- The printed height is correct exactly when (2,3) was not selected. -/
theorem printedTail_length_iff (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : IsB γ ∨ γ = .D) (t : Paintings dp γ w) :
    t.val.printedTail.length = tailSizeBD dp ↔ 0 ∉ w := by
  have he : t.val.printedTail.length = tailSizeBD dp + cutExcess dp w := by
    rcases ho with hb | rfl
    · exact printedTail_length_B h hw hb t
    exact printedTail_length_D h hw t
  rw [he, ← cutExcess_zero hw ho]
  omega

theorem printedTail_B_iff (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (hb : IsB γ) (t : Paintings dp γ w) :
    t.val.printedTail.Perm t.val.selectedTail ↔ 0 ∉ w := by
  refine ⟨fun hp ↦ (printedTail_length_iff h hw (.inl hb) t).mp
    (hp.length_eq.trans (selectedTail_length_B h hb t)), ?_⟩
  intro hz
  have ht : IsB t.val.γ := t.property.1.symm ▸ hb
  have he : t.val.γ ≠ .D := by rw [t.property.1]; rcases hb with rfl | rfl <;> decide
  have hs := B_slots hb t
  rw [ite_eq_right hz] at hs
  have hl := row_le dp (show 2 ≤ 3 by decide)
  simp only [Prod.mk.injEq] at hs
  rw [printedTail, ite_eq_right he, selectedTail_B ht (by omega)]

/-- The two failures in §10.5 are independent. This includes the formal empty tail. -/
theorem printedTail_D_iff (h : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (t : Paintings dp .D w) :
    t.val.printedTail.Perm t.val.selectedTail ↔
      0 ∉ w ∧ (t.val.endpointD → .c ∉ t.val.excessD) := by
  by_cases hz : 0 ∈ w
  · have hn := mt (printedTail_length_iff h hw (.inr rfl) t).mp (not_not.mpr hz)
    exact iff_of_false (fun hp ↦ hn (hp.length_eq.trans (selectedTail_length_D h t)))
      (fun hh ↦ hh.1 hz)
  rw [and_iff_right hz, printedTail, ite_eq_left t.property.1]
  by_cases he : t.val.P.shape.colLen 0 = 0
  · have hn : ¬t.val.endpointD := by
      intro hh
      have hi : t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 := hh.1
      have := t.val.P.shape.colLen_anti 0 1 (by decide)
      omega
    simp [he, selectedTail, t.property.1, hn]
  have hs := D_slots t
  rw [ite_eq_right hz] at hs
  have hl := row_le dp (show 2 ≤ 3 by decide)
  simp only [Prod.mk.injEq] at hs
  rw [ite_eq_right he, selectedTail_D t.property.1 he (by omega),
    endpointTail_perm_iff t.property.1]

end DualPart
