import CombUnipotent.CountingProof.PrintedTail
import CombUnipotent.CountingProof.SelectedSymbol

/-! # The last-box shortcut in standalone.py

Compare the branches of compute_tail_symbol with the maximum in the
layer order on the multiset in Counting (10.7) and Construction (11.4).
Here the input has already passed the painting tests.
-/

namespace PBP.Legacy
open DualPart

variable {τ : PBP} {U : PaintedYoungDiagram} {m : ℕ} {x : DRCSymbol}

def bottom (U : PaintedYoungDiagram) := U.paint (U.shape.colLen 0 - 1) 0

theorem max_symbol {l : List DRCSymbol} (hm : x ∈ l)
    (hl : ∀ y ∈ l, y.layerOrd ≤ x.layerOrd) : l.argmax DRCSymbol.layerOrd = some x := by
  cases he : l.argmax DRCSymbol.layerOrd with
  | none => exact (by rw [List.argmax_eq_none.mp he] at hm; contradiction)
  | some y =>
    have ha := List.le_of_mem_argmax (f := DRCSymbol.layerOrd) (m := y) hm he
    have hb := hl y (List.argmax_mem (f := DRCSymbol.layerOrd) he)
    exact congrArg some (PBP.DRCSymbol.eq_of_layerOrd_eq (le_antisymm hb ha))

theorem bottom_mem (h : m < U.shape.colLen 0) : bottom U ∈ slice U m := by
  refine List.mem_map.mpr ⟨U.shape.colLen 0 - 1 - m,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le (by omega : m ≤ U.shape.colLen 0 - 1)]
  rfl

theorem le_bottom (hm : U.layerMonotone) (hx : x ∈ slice U m) :
    x.layerOrd ≤ (bottom U).layerOrd := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  exact hm _ _ _ _ (by omega) le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

theorem slice_max (hm : U.layerMonotone) (h : m < U.shape.colLen 0) :
    (slice U m).argmax DRCSymbol.layerOrd = some (bottom U) :=
  max_symbol (bottom_mem h) fun _ ↦ le_bottom hm

/-- B branch on the original input label. The program uses the shared
boundary symbol only when the excess is empty. -/
def rawB (τ : PBP) : DRCSymbol :=
  if τ.Q.shape.colLen 0 ≤ τ.P.shape.colLen 0 then τ.tailExtraB else bottom τ.Q

/-- The cut m can be either the printed cut or the selection-aware cut. -/
def missesB (τ : PBP) (m : ℕ) : Prop :=
  τ.P.shape.colLen 0 < τ.Q.shape.colLen 0 ∧ τ.γ = .Bplus ∧
  (m = 0 ∨ τ.Q.paint (m-1) 0 = .dot ∨ τ.Q.paint (m-1) 0 = .s) ∧
  (bottom τ.Q = .s ∨ bottom τ.Q = .r)

instance (τ : PBP) (m : ℕ) : Decidable (missesB τ m) := by unfold missesB; infer_instance

private theorem bottom_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 < τ.Q.shape.colLen 0) :
    bottom τ.Q = .s ∨ bottom τ.Q = .r ∨ bottom τ.Q = .d := by
  have hm : (τ.Q.shape.colLen 0 - 1,0) ∈ τ.Q.shape :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hn : bottom τ.Q ≠ .dot := by
    intro he
    have := YoungDiagram.mem_iff_lt_colLen.mp ((τ.dot_match _ _).mpr ⟨hm,he⟩).1
    omega
  have h := τ.sym_Q _ _ hm
  unfold bottom at *
  rcases hb with h'|h' <;> simpa [DRCSymbol.allowed,h',hn] using h

private theorem extra_dominates (hb : IsB τ.γ)
    (hl : τ.P.shape.colLen 0 < τ.Q.shape.colLen 0) (hu : m ≤ τ.Q.shape.colLen 0) :
    (bottom τ.Q).layerOrd < (τ.extraBAt m).layerOrd ↔ missesB τ m := by
  have hh := bottom_B hb hl
  have he : 0 < m → (τ.Q.paint (m-1) 0).layerOrd ≤ (bottom τ.Q).layerOrd := by
    intro hp
    exact τ.mono_Q _ _ _ _ (by omega) le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  simp only [extraBAt,missesB,hl,true_and]
  by_cases ha : m = 0 ∨ τ.Q.paint (m-1) 0 = .dot ∨ τ.Q.paint (m-1) 0 = .s
  · rw [ite_eq_left ha,and_iff_right ha]
    rcases hh with e|e|e <;> by_cases hγ : τ.γ = .Bplus <;> simp [e,hγ,DRCSymbol.layerOrd]
  · rw [ite_eq_right ha]
    simp [ha,not_lt.mpr (he (by omega))]

theorem symbol_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ m) (hu : m ≤ τ.Q.shape.colLen 0) :
    (τ.extraBAt m :: slice τ.Q m).argmax DRCSymbol.layerOrd =
      some (if missesB τ m then .c else rawB τ) := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · have he : m = τ.P.shape.colLen 0 := by omega
    have hn : ¬ missesB τ m := fun hi ↦ (Nat.lt_irrefl _ (h ▸ hi.1))
    have hx : slice τ.Q m = [] := by simp [slice,show τ.Q.shape.colLen 0 - m = 0 by omega]
    rw [ite_eq_right hn,hx,he,rawB,ite_eq_left h.symm.le]
    rfl
  rw [rawB,ite_eq_right (not_le.mpr h)]
  have hm : (bottom τ.Q) ∈ τ.extraBAt m :: slice τ.Q m ∨ missesB τ m := by
    rcases hu.eq_or_lt with he|he
    · subst m
      have hq : τ.Q.shape.colLen 0 ≠ 0 := by omega
      change bottom τ.Q ∈ (if τ.Q.shape.colLen 0 = 0 ∨ bottom τ.Q = .dot ∨ bottom τ.Q = .s
        then if τ.γ = .Bplus then .c else .s else bottom τ.Q) :: _ ∨ _
      rcases bottom_B hb h with e|e|e <;> by_cases hγ : τ.γ = .Bplus <;>
        simp only [missesB,h,hq,hγ,bottom,↓reduceIte] <;> simp_all [bottom]
    exact .inl (List.mem_cons.mpr (.inr (bottom_mem he)))
  split
  · next hx =>
    have he : τ.extraBAt m = .c := by rw [extraBAt,ite_eq_left hx.2.2.1,ite_eq_left hx.2.1]
    rw [he]
    apply max_symbol (by simp)
    rintro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · apply (le_bottom τ.mono_Q hy).trans
      rcases hx.2.2.2 with e|e <;> rw [e] <;> decide
  · next hx =>
    apply max_symbol (hm.resolve_right hx)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_of_not_gt (mt (extra_dominates hb h hu).mp hx)
    exact le_bottom τ.mono_Q hy

theorem paper_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.paperTailSymbol = some (if missesB τ (τ.P.shape.colLen 0) then .c else rawB τ) := by
  have h := symbol_B hb le_rfl hl
  rcases hb with e|e <;> rw [paperTailSymbol,paperTailSymbols,e] <;> exact h

theorem selected_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.selectedSymbol = some (if missesB τ τ.cutB then .c else rawB τ) := by
  have h := symbol_B hb (le_max_left _ _) (max_le hl (τ.Q.shape.colLen_anti 0 1 (by decide)))
  rcases hb with e|e <;> rw [selectedSymbol,selectedTail,e] <;> exact h

theorem miss_B_values (h : missesB τ m) : rawB τ = .s ∨ rawB τ = .r := by
  rw [rawB,ite_eq_right (not_le.mpr h.1)]
  exact h.2.2.2

theorem paper_B_error (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.paperTailSymbol ≠ some (rawB τ) ↔ missesB τ (τ.P.shape.colLen 0) := by
  rw [paper_B hb hl]
  split
  · next h => rcases miss_B_values h with e|e <;> simp [e,h]
  · simp_all

theorem selected_B_error (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.selectedSymbol ≠ some (rawB τ) ↔ missesB τ τ.cutB := by
  rw [selected_B hb hl]
  split
  · next h => rcases miss_B_values h with e|e <;> simp [e,h]
  · simp_all

theorem epsilon_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.epsilon = 0 ↔ rawB τ = .d := by
  rw [epsilon_zero_iff_paperTailSymbol_d (.inl ⟨hb,hl⟩),paper_B hb hl]
  split
  · next h => rcases miss_B_values h with e|e <;> simp [e]
  · simp

theorem ss_B (hb : IsB τ.γ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.selectedSymbol = some .s ↔ rawB τ = .s ∧ τ.γ ≠ .Bplus := by
  rw [selected_B hb hl]
  split
  · next h => simp [h.2.1]
  · next h =>
    rw [Option.some.injEq]
    refine (and_iff_left_of_imp ?_).symm
    intro hs hγ
    apply h
    unfold rawB at hs
    split at hs
    · unfold tailExtraB at hs
      split_ifs at hs
      grind
    · next he =>
      refine ⟨lt_of_not_ge he,hγ,?_,Or.inl hs⟩
      by_cases hm : τ.cutB = 0
      · exact Or.inl hm
      have hu : τ.cutB ≤ τ.Q.shape.colLen 0 :=
        max_le hl (τ.Q.shape.colLen_anti 0 1 (by decide))
      have hn : (τ.Q.paint (τ.cutB-1) 0).layerOrd ≤ (bottom τ.Q).layerOrd :=
        τ.mono_Q _ _ _ _ (by omega) le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      rw [hs] at hn
      right
      revert hn
      cases τ.Q.paint (τ.cutB-1) 0 <;> decide

end PBP.Legacy
