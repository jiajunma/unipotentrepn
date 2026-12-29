import CombUnipotent.CountingProof.SelectedSymbol
import CombUnipotent.MYD.CMDescentTotal

/-!
# Counting 10.8 for every symplectic and metaplectic input

The rank zero source is metaplectic. The two empty paintings of type B
have different labels and only the positive label is in the image.
-/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {ρ : PBP}

/-- Equation (10.5) with the empty left column. -/
theorem cmDescend_zero (h : OrbitInput [] (cmLabel b)) (hw : w ∈ selections [] (cmLabel b))
    (t : Paintings [] (cmLabel b) w) :
    b = true ∧ (cmDescend h.parity hw t).γ = .Bplus ∧ (cmDescend h.parity hw t).depth = 0 := by
  have he : w = ∅ := by simpa [selections,primitivePairs,regular] using hw
  subst w
  cases b with
  | false => have := h.length_C rfl; simp at this
  | true =>
    rw [cmDescend_of_absent h.parity hw (by simp)]
    have hg : t.val.γ = .M := t.property.1
    have ht : t.val ∈ atSelection [] .M ∅ := (mem_atSelection ..).mpr t.property
    have hn := (special_nil t.val).mp (by unfold Special; rwa [hg])
    have hk := t.val.isDescent_descended
    exact ⟨rfl,empty_M_label hn hg hk,hk.empty hn⟩

/-- Both clauses of Proposition 10.8 on (10.6), including absent rows.
The last letter is computed on the descended selection itself. -/
theorem prop_10_8_total (h : OrbitInput dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b)) :
    (∃! t, cmDescend h.parity hw t = ρ) ↔
      ρ ∈ bdList dp.tail b w.descendCM ∧
        (first dp = second dp → ρ.selectedSymbol ≠ some .s) := by
  cases dp with
  | cons x dp =>
    rw [first_cons,← first_tail,List.tail_cons]
    exact prop_10_8_selected h hw
  | nil =>
    have he : w = ∅ := by simpa [selections,primitivePairs,regular] using hw
    subst w
    cases b with
    | false => have := h.length_C rfl; simp at this
    | true =>
      rw [show PPSet.descendCM ∅ = ∅ by ext; simp [PPSet.mem_descendCM]]
      have hs := prop_11_16_bijOn h (Or.inr rfl)
      have he : ρ ∈ cmDescentImage [] (cmLabel true) ↔
          ρ ∈ bdList [] true ∅ ∧ (first [] = second [] → ρ.selectedSymbol ≠ some .s) := by
        have ht : ρ ∈ bdList [] true ∅ ↔ Special [] ρ ∧ (cmLabel true).IsLiftFrom ρ.γ := by
          rw [mem_bdSpecial]
          cases e : ρ.γ <;> simp [ordinary,bdLabel,cmLabel,RootType.IsLiftFrom,RootType.dualDescent]
        change (Special [] ρ ∧ (cmLabel true).IsLiftFrom ρ.γ ∧
          (first [] = second [] → ρ.paperTailSymbol ≠ some .s)) ↔ _
        rw [← and_assoc,← ht]
        apply and_congr_right_iff.mpr
        intro hr
        rw [← symbol_not_s,class_eq_selected hr,ρ.selected_not_s]
      rw [List.tail_nil,← he]
      constructor
      · rintro ⟨t,rfl,_⟩
        rw [cmDescend_of_absent h.parity hw (by simp)]
        exact hs.mapsTo (show t.val ∈ atSelection [] (cmLabel true) ∅ from
          (mem_atSelection ..).mpr t.property)
      · intro hρ
        obtain ⟨τ,ht,hd⟩ := hs.surjOn hρ
        let t : Paintings [] (cmLabel true) ∅ := ⟨τ,(mem_atSelection ..).mp ht⟩
        have hx : cmDescend h.parity hw t = ρ := by
          rw [cmDescend_of_absent h.parity hw (by simp)]
          exact hd
        exact ⟨t,hx,fun _ hu ↦ cmDescend_injective h.parity hw (hu.trans hx.symm)⟩

theorem cmDescend_range (h : OrbitInput dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b)) :
    Set.range (cmDescend h.parity hw) =
      {ρ | ρ ∈ bdList dp.tail b w.descendCM ∧
        (first dp = second dp → ρ.selectedSymbol ≠ some .s)} := by
  ext ρ
  apply Iff.trans _ (prop_10_8_total (ρ := ρ) h hw)
  exact ⟨fun ⟨t,ht⟩ ↦ ⟨t,ht,fun _ hu ↦ cmDescend_injective h.parity hw (hu.trans ht.symm)⟩,
    ExistsUnique.exists⟩

end DualPart.Counting
