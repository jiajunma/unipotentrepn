import CombUnipotent.CountingProof.LegacyTail

/-! # The type D branch of compute_tail_symbol, with and without dpart -/

namespace PBP.Legacy
open DualPart

variable {τ : PBP} {dp : DualPart} {w : PPSet}

/-- On a legal nonempty D painting the only possible short case has
one excess cell. The label d on the empty input is the convention of
Counting, not a further descent step in Construction. -/
def rawD (τ : PBP) (supplied : Bool) : DRCSymbol :=
  if τ.P.shape.colLen 0 = 0 then .d
  else if τ.P.shape.colLen 0 = τ.Q.shape.colLen 0 + 1 ∧ supplied ∧ τ.endpointD
  then .c else bottom τ.P

theorem endpoint_test (h : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (t : Paintings dp .D w) :
    t.val.endpointD ↔
      (row dp 2 = row dp 3 ∧ 0 < row dp 2) ∧
      t.val.P.paint (t.val.Q.shape.colLen 0) 0 = .r ∧
      t.val.P.paint (t.val.Q.shape.colLen 0) 1 = .c ∧
      (bottom t.val.P = .r ∨ bottom t.val.P = .d) := by
  have he := printed_tie_D h hw t
  unfold endpointD
  dsimp only
  by_cases h₁ : t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1
  · have h₂ := he.mp h₁
    simp [h₁,h₂.1,h₂.2,bottom]
  · have hn : ¬ (row dp 2 = row dp 3 ∧ 0 < row dp 2) := by omega
    simp [h₁,hn]

def missesD (τ : PBP) (supplied : Bool) : Prop :=
  τ.endpointD ∧ bottom τ.P = .r ∧
    (supplied = false ∨ τ.Q.shape.colLen 0 + 1 < τ.P.shape.colLen 0)

instance (τ : PBP) (supplied : Bool) : Decidable (missesD τ supplied) := by
  unfold missesD
  infer_instance

private theorem head_D (he : τ.endpointD) : τ.excessD = .r :: τ.excessD.tail := by
  have hb : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := he.1
  have hr := he.2.1
  rw [hb, Nat.add_sub_cancel] at hr
  have hlen : 0 < τ.tailLen_D := by
    have := τ.P.shape.colLen_anti 0 1 (by decide)
    unfold tailLen_D
    omega
  rw [excessD, show τ.tailLen_D = τ.tailLen_D - 1 + 1 from (Nat.sub_add_cancel hlen).symm,
    List.range_succ_eq_map, List.map_cons, Nat.add_zero, hr]
  rfl

theorem end_D (he : τ.endpointD) (hr : bottom τ.P = .r) : τ.correctD := by
  rw [correctD_iff]
  refine ⟨he,?_⟩
  intro hc
  have hn := le_bottom (m := τ.Q.shape.colLen 0) (x := .c) τ.mono_P hc
  rw [hr] at hn
  contradiction

private theorem replaced_D (he : τ.endpointD) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) :
    (DRCSymbol.c :: τ.excessD.tail).argmax DRCSymbol.layerOrd =
      some (if bottom τ.P = .r then .c else bottom τ.P) := by
  split
  · next hr =>
    apply max_symbol (by simp)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    have hh := le_bottom (m := τ.Q.shape.colLen 0) (x := y) τ.mono_P (List.mem_of_mem_tail hy)
    rw [hr] at hh
    exact hh.trans (by decide)
  · next hn =>
    have hd : bottom τ.P = .d := he.2.2.2.resolve_left hn
    have hh : bottom τ.P ∈ τ.excessD := bottom_mem hl
    rw [head_D he,List.mem_cons] at hh
    apply max_symbol (List.mem_cons.mpr (.inr (hh.resolve_left hn)))
    intro y _
    rw [hd]
    cases y <;> decide

/-- Both the printed endpoint multiset and the interval correction have
the same maximum, even if the printed multiset contains a repeated c. -/
def resultD (τ : PBP) : DRCSymbol :=
  if τ.endpointD ∧ bottom τ.P = .r then .c else bottom τ.P

theorem printed_D (hd : τ.γ = .D) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) :
    τ.printedTail.argmax DRCSymbol.layerOrd = some (resultD τ) := by
  rw [printedTail,ite_eq_left hd,ite_eq_right (by omega),endpointTail,resultD]
  by_cases he : τ.endpointD
  · simp only [he,true_and,↓reduceIte]
    exact replaced_D he hl
  · simp only [he,false_and,↓reduceIte]
    exact slice_max τ.mono_P hl

theorem paper_D (hd : τ.γ = .D) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) :
    τ.paperTailSymbol = some (resultD τ) := by
  rw [paperTailSymbol,paperTailSymbols,hd,resultD]
  by_cases he : τ.correctD
  · have hp := ((τ.correctD_iff).mp he).1
    simp only [he,hp,true_and,↓reduceIte]
    exact replaced_D hp hl
  · have hn : ¬(τ.endpointD ∧ bottom τ.P = .r) := fun h ↦ he (end_D h.1 h.2)
    simp only [he,hn,↓reduceIte]
    exact slice_max τ.mono_P hl

theorem selected_D (hd : τ.γ = .D) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) :
    τ.selectedSymbol = some (resultD τ) := by
  by_cases hw : τ.P.shape.colLen 1 ≤ τ.Q.shape.colLen 0 + 1
  · rw [selectedSymbol,selectedTail_D hd (by omega) hw]
    exact paper_D hd hl
  have he : ¬τ.endpointD := fun h ↦ hw h.1.le
  have hc : ¬τ.correctD := fun h ↦ hw h.1.le
  have ha := τ.P.shape.colLen_anti 0 1 (by decide)
  rw [selectedSymbol,selectedTail,hd,ite_eq_right (by omega)]
  dsimp only [resultD]
  rw [ite_eq_right hc,ite_eq_right (by simp [he])]
  exact slice_max τ.mono_P (by unfold cutD; omega)

theorem raw_D_result (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) (s : Bool) :
    resultD τ = if missesD τ s then .c else rawD τ s := by
  rw [rawD,ite_eq_right (by omega : τ.P.shape.colLen 0 ≠ 0),resultD]
  have h : τ.endpointD → τ.P.shape.colLen 0 = τ.Q.shape.colLen 0 + 1 → bottom τ.P = .r := by
    intro he hx
    have hb : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := he.1
    rw [bottom,hx,← hb]
    exact he.2.1
  unfold missesD
  cases s <;> split_ifs <;> grind

theorem miss_D_value {s : Bool} (hm : missesD τ s) : rawD τ s = .r := by
  have he := hm.1.1
  have ha := τ.P.shape.colLen_anti 0 1 (by decide)
  rw [rawD,ite_eq_right (by omega),ite_eq_right (by rcases hm.2.2 with h|h <;> simp [h,ne_of_gt])]
  exact hm.2.1

theorem selected_D_error (hd : τ.γ = .D) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0)
    (s : Bool) : τ.selectedSymbol ≠ some (rawD τ s) ↔ missesD τ s := by
  rw [selected_D hd hl,raw_D_result hl s]
  split
  · next h => simp [miss_D_value h,h]
  · simp_all

theorem epsilon_D (hd : τ.γ = .D) (hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0) (s : Bool) :
    τ.epsilon = 0 ↔ rawD τ s = .d := by
  rw [epsilon_zero_iff_paperTailSymbol_d (.inr ⟨hd,hl⟩),paper_D hd hl,raw_D_result hl s]
  split
  · next h => simp [miss_D_value h]
  · simp

theorem empty_D (hd : τ.γ = .D) (he : τ.P.shape.colLen 0 = 0) (s : Bool) :
    τ.selectedSymbol = some (rawD τ s) ∧ rawD τ s = .d := by
  simp [rawD,selectedSymbol,selectedTail,hd,he]

end PBP.Legacy
