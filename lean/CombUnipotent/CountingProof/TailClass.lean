import CombUnipotent.CountingProof.SelectedTail

/-!
# Three tail classes in Counting §10.6

The printed cut can give a word of the wrong length. The class test
remains valid: only the thresholds through s and through c matter.
-/

namespace SignatureCounts

open PBP

def wordClass (xs : List DRCSymbol) : TailClass :=
  match xs.argmax DRCSymbol.layerOrd with
  | none | some .d => .DD
  | some .r | some .c => .RC
  | some .s | some .dot => .SS

def Small (xs : List DRCSymbol) (k : ℕ) :=
  ∀ x ∈ xs, x.layerOrd ≤ k

variable {xs ys : List DRCSymbol} {k m : ℕ} {τ : PBP}

theorem class_eq (h : xs ≠ []) (h' : ys ≠ [])
    (hl : Small xs 1 ↔ Small ys 1) (hu : Small xs 3 ↔ Small ys 3) :
    wordClass xs = wordClass ys := by
  have aux {l : List DRCSymbol} {x : DRCSymbol}
      (hx : l.argmax DRCSymbol.layerOrd = some x) (a : ℕ) :
      Small l a ↔ x.layerOrd ≤ a :=
    ⟨fun ha ↦ ha x (List.argmax_mem (f := DRCSymbol.layerOrd) hx),
     fun ha _ hm ↦ le_trans (List.le_of_mem_argmax (f := DRCSymbol.layerOrd) (m := x) hm hx) ha⟩
  unfold wordClass
  cases hx : xs.argmax DRCSymbol.layerOrd with
  | none => exact (h (List.argmax_eq_none.mp hx)).elim
  | some x =>
    cases hy : ys.argmax DRCSymbol.layerOrd with
    | none => exact (h' (List.argmax_eq_none.mp hy)).elim
    | some y =>
      rw [aux hx,aux hy] at hl hu
      cases x <;> cases y <;> simp [DRCSymbol.layerOrd] at hl hu ⊢

theorem slice_small {U : PaintedYoungDiagram} :
    Small (slice U m) k ↔ ∀ i, m ≤ i → i < U.shape.colLen 0 → (U.paint i 0).layerOrd ≤ k := by
  simp only [Small,slice,List.forall_mem_map,List.mem_range]
  constructor
  · intro h i hi hu
    simpa only [Nat.add_sub_of_le hi] using h (i-m) (by omega)
  · exact fun h i hi ↦ h _ (Nat.le_add_right _ _) (by omega)

private theorem extra_small (τ : PBP) (m : ℕ) (hk : k = 1 ∨ k = 3) :
    (τ.extraBAt m).layerOrd ≤ k ↔
    (k = 3 ∨ τ.γ ≠ .Bplus) ∧ (m = 0 ∨ (τ.Q.paint (m-1) 0).layerOrd ≤ k) := by
  unfold extraBAt
  rcases hk with rfl | rfl <;> by_cases h : m = 0 <;> by_cases hg : τ.γ = .Bplus <;>
    cases τ.Q.paint (m-1) 0 <;> simp [h,hg,DRCSymbol.layerOrd]

theorem B_small (hm : m ≤ τ.Q.shape.colLen 0) (hk : k = 1 ∨ k = 3) :
    Small (τ.extraBAt m :: slice τ.Q m) k ↔ (k = 3 ∨ τ.γ ≠ .Bplus) ∧
      ∀ i < τ.Q.shape.colLen 0, (τ.Q.paint i 0).layerOrd ≤ k := by
  change (∀ x : DRCSymbol, x ∈ _ :: _ → x.layerOrd ≤ k) ↔ _
  rw [List.forall_mem_cons,extra_small τ m hk,show (∀ x ∈ slice τ.Q m, x.layerOrd ≤ k) =
    Small (slice τ.Q m) k from rfl,slice_small]
  constructor
  · rintro ⟨⟨hg,ha⟩,he⟩
    refine ⟨hg,?_⟩
    intro i hi
    by_cases hn : m ≤ i
    · exact he i hn hi
    · have hh := ha.resolve_left (by omega)
      exact (τ.mono_Q i 0 (m-1) 0 (by omega) le_rfl
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))).trans hh
  · rintro ⟨hg,hu⟩
    exact ⟨⟨hg,or_iff_not_imp_left.mpr fun hn ↦ hu _ (by omega)⟩,fun i _ ↦ hu i⟩

theorem D_small {U : PaintedYoungDiagram} (hm : m < U.shape.colLen 0)
    (hu : U.layerMonotone) :
    Small (slice U m) k ↔ ∀ i < U.shape.colLen 0, (U.paint i 0).layerOrd ≤ k := by
  rw [slice_small]
  constructor
  · intro h i hi
    have ha := h (U.shape.colLen 0 - 1) (by omega) (by omega)
    exact (hu i 0 _ 0 (by omega) le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))).trans ha
  · exact fun h i _ ↦ h i

theorem class_B (hb : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    tailClass τ = wordClass τ.selectedTail := by
  have hm : τ.cutB ≤ τ.Q.shape.colLen 0 :=
    max_le hl (τ.Q.shape.colLen_anti _ _ (by decide))
  have ho : τ.paperTailSymbols = τ.extraBAt (τ.P.shape.colLen 0) ::
      slice τ.Q (τ.P.shape.colLen 0) := by
    rcases hb with hg|hg <;> simp only [paperTailSymbols,hg] <;> rfl
  have hn : τ.selectedTail = τ.extraBAt τ.cutB :: slice τ.Q τ.cutB := by
    rcases hb with hg|hg <;> simp [selectedTail,hg]
  change wordClass τ.paperTailSymbols = _
  rw [ho,hn]
  apply class_eq (by simp) (by simp)
  · rw [B_small hl (Or.inl rfl),B_small hm (Or.inl rfl)]
  · rw [B_small hl (Or.inr rfl),B_small hm (Or.inr rfl)]

theorem class_D (hd : τ.γ = .D) :
    tailClass τ = wordClass τ.selectedTail := by
  change wordClass τ.paperTailSymbols = _
  by_cases he : τ.P.shape.colLen 0 = 0
  · have ht := τ.paperTailSymbols_length_D hd
    rw [tailLen_D,he,Nat.zero_sub] at ht
    rw [List.length_eq_zero_iff.mp ht,selectedTail,hd,ite_eq_left he]
    rfl
  by_cases hl : τ.P.shape.colLen 1 ≤ τ.Q.shape.colLen 0 + 1
  · rw [selectedTail_D hd he hl]
  have hc : ¬ τ.correctD := fun h ↦ hl h.1.le
  have ha := τ.P.shape.colLen_anti 0 1 (by decide)
  have hm : τ.cutD < τ.P.shape.colLen 0 := by unfold cutD; omega
  have hs : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0 := by omega
  have ne (m : ℕ) (h : m < τ.P.shape.colLen 0) : slice τ.P m ≠ [] := by
    intro hx
    have := congrArg List.length hx
    simp only [slice,List.length_map,List.length_range,List.length_nil] at this
    omega
  simp only [paperTailSymbols,selectedTail,hd,ite_eq_right hc,ite_eq_right he]
  apply class_eq (ne _ hs) (ne _ hm)
  · rw [D_small hs τ.mono_P,D_small hm τ.mono_P]
  · rw [D_small hs τ.mono_P,D_small hm τ.mono_P]

end SignatureCounts
