import CombUnipotent.MYD.EndpointShape
import CombUnipotent.CountingProof.OddTail
import CombUnipotent.CountingProof.TailLegality

/-!
# The row criterion for the two printed D tails

Construction extends a painting of the special shapes by a primitive
selection. Counting changes the shapes themselves with the selection.
The endpoint obstruction persists under those changes, while the wrong
cut in Counting occurs exactly when the first pair is selected.
-/

namespace DualPart
open PBP Counting
variable {dp : DualPart} {w : PPSet}

/-- For extended inputs, the printed and corrected Construction words
agree on every painting exactly in the injectivity range of (3.14). -/
theorem endpoint_tail_eq_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∀ τ : PBP, (τ,w) ∈ extended dp .D → τ.endpointTail = τ.paperTailSymbols) ↔
      row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
  rw [← endpoint_allowed_iff_rows hg hw]
  constructor
  · intro h τ ht
    exact (endpointTail_perm_iff ((mem_extended _ _ _ _).mp ht).2.1).mp
      (List.Perm.of_eq (h τ ht))
  · intro h τ ht
    have hd := ((mem_extended _ _ _ _).mp ht).2.1
    have he := τ.correctD_iff.trans (and_iff_left_of_imp (h τ ht))
    simp [endpointTail,paperTailSymbols,hd,he]

/-- On nonempty Construction inputs this is also the exact range of
existence of the printed column of the prescribed height. -/
theorem endpoint_tail_fits_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp))
    (hp : 0 < row dp 1) :
    (∀ τ : PBP, (τ,w) ∈ extended dp .D → FitsTail dp τ.endpointTail) ↔
      row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
  rw [← endpoint_allowed_iff_rows hg hw]
  refine forall_congr' fun τ ↦ imp_congr_right fun ht ↦ ?_
  obtain ⟨_,hd,hP,hQ⟩ := (mem_extended _ _ _ _).mp ht
  have hn : τ.P.shape.colLen 0 ≠ 0 := by rw [hP,shapes_first_D]; omega
  let t : Paintings dp .D ∅ := ⟨τ,hd,hP,hQ⟩
  have h₀ : ∅ ∈ selections dp .D := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have h := (printedTail_fits_iff hg h₀ (.inr rfl) t).trans (printedTail_D_iff hg h₀ t)
  simpa [t,printedTail,hd,hn] using h

/-- The offending printed Construction tail has exactly two c's. -/
theorem endpoint_tail_two_c_iff_rows (hg : GoodParity dp .D) (hw : w.IsPrimitiveFor .D (row dp)) :
    (∃ τ : PBP, (τ,w) ∈ extended dp .D ∧ τ.endpointTail.count .c = 2) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  rw [← endpoint_excess_iff_rows hg hw]
  constructor
  · rintro ⟨τ,ht,hh⟩
    have hu : τ.excessD.count .c ≤ 1 := by
      rw [count_excessD]
      exact countCol0_le_one_of_unique _ _ _ _ (τ.col_c_P 0)
    rw [endpointTail] at hh
    split at hh
    · rename_i he
      rw [List.count_cons_self] at hh
      have : τ.excessD.tail.count .c ≤ τ.excessD.count .c := List.count_tail_le
      exact ⟨τ,ht,he,List.count_pos_iff.mp (by omega)⟩
    · omega
  · rintro ⟨τ,ht,he,hc⟩
    exact ⟨τ,ht,endpointTail_two_c he hc⟩

namespace OddSwap.Exchange
variable {P Q P' Q' : YoungDiagram} {k X Y : ℕ}

/-- The endpoint test itself is stable under selection changes. -/
theorem endpoint (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) : (r.equivD τ).val.endpointD ↔ τ.val.endpointD := by
  simp only [endpointD,(r.equivD τ).property.2.1,(r.equivD τ).property.2.2,
    τ.property.2.1,τ.property.2.2]
  by_cases hk : k = 0
  · subst k
    rw [r.srcP,r.srcQ,r.dstP,r.dstQ]
    simp [r.lt.ne,r.lt.ne']
  rw [r.left 1 (by omega),r.left 0 (by omega),r.right 0 (by omega)]
  apply and_congr_right_iff.mpr
  intro he
  have hp := P.colLen_anti 0 1 (by decide)
  have hh : 1 = k → X ≤ P.colLen 1 - 1 := by
    intro hj
    have := r.prev 0 hj.symm
    omega
  rw [r.untouched τ (j := 1) (by omega) (by omega) hh,
    r.untouched τ (j := 0) (Nat.zero_le k) (by omega) (by omega),
    r.untouched τ (j := 0) (Nat.zero_le k) (by omega) (by omega)]

/-- Both the endpoint and the interval test are preserved. -/
theorem excluded (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) :
    ((r.equivD τ).val.endpointD ∧ .c ∈ (r.equivD τ).val.excessD) ↔
      τ.val.endpointD ∧ .c ∈ τ.val.excessD := by
  have he := r.endpoint τ
  have hc := r.correction τ
  rw [correctD_iff,correctD_iff] at hc
  tauto

end OddSwap.Exchange

theorem pairShiftD_excluded (hg : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (t : Paintings dp .D w) :
    ((pairShiftD hg hw t).val.endpointD ∧ .c ∈ (pairShiftD hg hw t).val.excessD) ↔
      t.val.endpointD ∧ .c ∈ t.val.excessD := by
  apply Iff.of_eq
  exact reduceSelection_preserves _ (fun τ ↦ τ.endpointD ∧ .c ∈ τ.excessD)
    (fun {_} hs {_} hk τ ↦ propext ((OddSwap.exchangeD hg hs hk).excluded τ)) hw t

/-- In Counting, an exceptional painting exists on the actual selected
shapes for precisely the same rows as on the special shapes. -/
theorem selected_excess_iff_rows (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) :
    (∃ t : Paintings dp .D w, t.val.endpointD ∧ .c ∈ t.val.excessD) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  have hw' := (mem_selections _ _ _).mp hw
  rw [← endpoint_excess_iff_rows hg hw']
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(mem_extended _ _ _ _).mpr ⟨hw',(pairShiftD hg hw t).property⟩,
      (pairShiftD_excluded hg hw t).mpr h⟩
  · rintro ⟨τ,ht,h⟩
    let t : Paintings dp .D ∅ := ⟨τ,((mem_extended _ _ _ _).mp ht).2⟩
    refine ⟨(pairShiftD hg hw).symm t,(pairShiftD_excluded hg hw _).mp ?_⟩
    rw [Equiv.apply_symm_apply]
    exact h

/-- A witness even when the first two rows have no gap. Fill the dots,
put c at the bottom of each nonempty excess, and use r elsewhere. -/
theorem special_paintings_D_nonempty (dp : DualPart) : Nonempty (Paintings dp .D ∅) := by
  let P := (shapes dp .D ∅).1
  let Q := (shapes dp .D ∅).2
  let A : OddSwap.Chain := ⟨Q.colLen,fun j ↦ max (Q.colLen j) (P.colLen j - 1),P.colLen⟩
  have h : A.Valid P.colLen Q.colLen := by
    constructor
    · intro j
      have : Q.colLen j ≤ P.colLen j := (endpoint_interlace dp j).1
      simp [A,OddSwap.Chain.cuts]
      omega
    · intro j
      have : P.colLen (j+1) ≤ Q.colLen j + 1 := (endpoint_interlace dp j).2
      have := Q.colLen_anti j (j+1) (Nat.le_succ _)
      have := P.colLen_anti j (j+1) (Nat.le_succ _)
      simp [A,OddSwap.Chain.cuts]
      omega
  exact ⟨(OddSwap.Chain.dEquiv P Q).symm ⟨A,h⟩⟩

theorem selected_paintings_D_nonempty (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) :
    Nonempty (Paintings dp .D w) :=
  (pairShiftD hg hw).nonempty_congr.mpr (special_paintings_D_nonempty dp)

/-- Exact validity range on the selected shapes in Counting. Selecting
(2,3) creates an independent height error, even without an endpoint error. -/
theorem selected_printed_tail_iff_rows (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) :
    (∀ t : Paintings dp .D w, FitsTail dp t.val.printedTail) ↔
      0 ∉ w ∧ (row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2) := by
  have hw' := (mem_selections _ _ _).mp hw
  rw [← endpoint_allowed_iff_rows hg hw']
  have h : (∃ t : Paintings dp .D w, t.val.endpointD ∧ .c ∈ t.val.excessD) ↔
      ∃ τ : PBP, (τ,w) ∈ extended dp .D ∧ τ.endpointD ∧ .c ∈ τ.excessD :=
    (selected_excess_iff_rows hg hw).trans (endpoint_excess_iff_rows hg hw').symm
  have he (t : Paintings dp .D w) := (printedTail_fits_iff hg hw (.inr rfl) t).trans
    (printedTail_D_iff hg hw t)
  constructor
  · intro hall
    obtain ⟨s⟩ := selected_paintings_D_nonempty hg hw
    refine ⟨((he s).mp (hall s)).1,?_⟩
    intro τ ht hτ hc
    obtain ⟨t,h₁,h₂⟩ := h.mpr ⟨τ,ht,hτ,hc⟩
    exact ((he t).mp (hall t)).2 h₁ h₂
  · rintro ⟨hz,ha⟩ t
    refine (he t).mpr ⟨hz,?_⟩
    intro h₁ h₂
    obtain ⟨τ,ht,hτ,hc⟩ := h.mp ⟨t,h₁,h₂⟩
    exact ha τ ht hτ hc

/-- Quantifying also over the selection excludes every positive strict
drop from row two to row three, since then (2,3) may be selected. -/
theorem all_selected_printed_tail_iff_rows (hg : GoodParity dp .D) :
    (∀ w ∈ selections dp .D, ∀ t : Paintings dp .D w, FitsTail dp t.val.printedTail) ↔
      row dp 3 = 0 ∨ (row dp 2 = row dp 3 ∧ row dp 1 ≤ row dp 2 + 2) := by
  have h₁ : 0 ∈ primitivePairs dp .D ↔ row dp 3 < row dp 2 ∧ 0 < row dp 3 := by
    simpa [oddRows,RootType.pairStart] using mem_primitivePairs_of_goodParity hg 0
  have h₂ := row_le dp (show 2 ≤ 3 by decide)
  constructor
  · intro h
    have hw : primitivePairs dp .D ∈ selections dp .D :=
      Finset.mem_powerset.mpr (Finset.Subset.refl _)
    obtain ⟨hz,hr⟩ := (selected_printed_tail_iff_rows hg hw).mp (h _ hw)
    rw [h₁] at hz
    omega
  · intro h w hw
    apply (selected_printed_tail_iff_rows hg hw).mpr
    exact ⟨fun hz ↦ (by have := h₁.mp (Finset.mem_powerset.mp hw hz); omega),by omega⟩

end DualPart
