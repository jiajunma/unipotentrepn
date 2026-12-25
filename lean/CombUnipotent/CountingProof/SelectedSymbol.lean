import CombUnipotent.CountingProof.CMTargets

/-! # The last symbol x and bit ε for the full selection -/

namespace PBP

open SignatureCounts

def selectedSymbol (τ : PBP) := τ.selectedTail.argmax DRCSymbol.layerOrd

def selectedExp (τ : PBP) : Exponent :=
  let u := (τ.selectedTail.map DRCSymbol.tailContrib).sum
  (u.1.toNat,u.2.toNat)

def selectedBit (τ : PBP) : Fin 2 :=
  if τ.selectedSymbol = some .d then 0 else 1

theorem selected_no_dot (τ : PBP) : .dot ∉ τ.selectedTail := by
  have hb (hg : IsB τ.γ) : .dot ∉ τ.selectedTail := by
    have he : τ.selectedTail = τ.extraBAt τ.cutB :: slice τ.Q τ.cutB := by
      rcases hg with h|h <;> simp [selectedTail,h]
    rw [he,List.mem_cons]
    rintro (h|h)
    · unfold extraBAt at h
      split_ifs at h <;> grind
    · obtain ⟨i,hi,hp⟩ := List.mem_map.mp h
      have hh := List.mem_range.mp hi
      have hl : τ.P.shape.colLen 0 ≤ τ.cutB := le_max_left _ _
      have hm : (τ.cutB+i,0) ∈ τ.Q.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := YoungDiagram.mem_iff_lt_colLen.mp ((τ.dot_match _ _).mpr ⟨hm,hp⟩).1
      omega
  cases hg : τ.γ with
  | Bplus => exact hb (Or.inl hg)
  | Bminus => exact hb (Or.inr hg)
  | C | M => simp [selectedTail,hg]
  | D =>
    have hn : .dot ∉ slice τ.P τ.cutD := by
      intro h
      obtain ⟨i,hi,hp⟩ := List.mem_map.mp h
      have hh := List.mem_range.mp hi
      have hl : τ.Q.shape.colLen 0 ≤ τ.cutD := le_max_left _ _
      have hm : (τ.cutD+i,0) ∈ τ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := YoungDiagram.mem_iff_lt_colLen.mp ((τ.dot_match _ _).mp ⟨hm,hp⟩).1
      omega
    simp only [selectedTail,hg]
    split_ifs
    · simp
    · simp only [List.mem_cons,reduceCtorEq,false_or]
      exact fun h ↦ hn (List.mem_of_mem_tail h)
    · exact hn

theorem selected_not_s (τ : PBP) :
    wordClass τ.selectedTail ≠ .SS ↔ τ.selectedSymbol ≠ some .s := by
  have hn : τ.selectedSymbol ≠ some .dot := fun h ↦
    τ.selected_no_dot (List.argmax_mem (f := DRCSymbol.layerOrd) h)
  unfold selectedSymbol at hn ⊢
  unfold wordClass
  cases he : τ.selectedTail.argmax DRCSymbol.layerOrd with
  | none => simp
  | some a => cases a <;> simp_all

end PBP

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x : ℕ} {ρ : PBP}

theorem class_eq_selected (ht : ρ ∈ bdList dp b w) : tailClass ρ = wordClass ρ.selectedTail := by
  obtain ⟨he,hρ⟩ := mem_bdList.mp ht
  rcases bd_orthogonal he with hb|hd
  · exact class_B hb (B_bound hb hρ)
  · exact class_D hd

/-- (10.6) using exactly x of §10.5 on the smaller diagram. -/
theorem prop_10_8_selected (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (∃! t, cmDescend h.parity hw t = ρ) ↔ ρ ∈ bdList dp b w.descendCM ∧
      (x = first dp → ρ.selectedSymbol ≠ some .s) := by
  rw [prop_10_8 h hw]
  apply and_congr_right_iff.mpr
  intro ht
  rw [← symbol_not_s, class_eq_selected ht,ρ.selected_not_s]

end DualPart.Counting
