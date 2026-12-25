import CombUnipotent.CountingProof.LayerCuts

/-!
# Recovering a signature from the integer coordinates

The difference between the numbers of r and s is the sum of the
second differences of the first three heights. Together with the
number of boxes and the label, this determines the signature.
-/

namespace LayerCuts

open Cuts Finset

variable {P Q P' Q' : YoungDiagram} {D : PaintedYoungDiagram} {γ : RootType} {N : ℕ}

theorem width_bound {i j : ℕ} (h : (i,j) ∈ P) (hn : P.rowLen 0 ≤ N) : j < N :=
  (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le ((P.rowLen_anti _ _ (Nat.zero_le i)).trans hn)

theorem card_cols (P : YoungDiagram) (hn : P.rowLen 0 ≤ N) :
    P.cells.card = ∑ j ∈ range N, P.colLen j := by
  simp only [YoungDiagram.colLen_eq_card, YoungDiagram.col]
  exact card_eq_sum_card_fiberwise fun _ hm ↦ mem_range.mpr (width_bound hm hn)

theorem zero_col (h : P.rowLen 0 ≤ N) : P.colLen N = 0 := by
  by_contra! he
  have hu := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero he)
  exact (width_bound hu h).false

private theorem count_interval {x : DRCSymbol} (hx : x ≠ .dot) {a b : ℕ → ℕ}
    (he : ∀ i j, D.paint i j = x ↔ a j ≤ i ∧ i < b j)
    (hn : D.shape.rowLen 0 ≤ N) :
    D.countSym x = ∑ j ∈ range N, (b j - a j) := by
  unfold PaintedYoungDiagram.countSym
  rw [card_eq_sum_card_fiberwise (t := range N) (f := Prod.snd)
    (fun _ h ↦ mem_range.mpr (width_bound (mem_filter.mp h).1 hn))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Nat.card_Ico]
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨i,k⟩ hk
    simp only [mem_filter] at hk
    exact mem_Ico.mpr ((he i j).mp (hk.2 ▸ hk.1.2))
  · intro v hv w hw heq
    exact Prod.ext heq ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  · intro i hi
    have hx' := (he i j).mpr (mem_Ico.mp hi)
    exact ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨D.cell_of_ne_dot hx hx',hx'⟩,rfl⟩,rfl⟩

def Cuts.delta (A : Cuts) (j : ℕ) : ℤ := A.r j + (A.z j : ℤ) - 2 * (A.t j : ℤ)

def Table.weight (T : Table γ P Q) (N : ℕ) : ℤ :=
  ∑ j ∈ range N, (T.left.delta j + T.right.delta j)

theorem read_delta {hm : D.layerMonotone} (hn : D.shape.rowLen 0 ≤ N)
    (h : (read D hm).Valid D.shape.colLen) :
    ∑ j ∈ range N, (read D hm).delta j = (D.countSym .r : ℤ) - (D.countSym .s : ℤ) := by
  rw [count_interval (by decide : DRCSymbol.r ≠ .dot) (fun _ _ ↦ read_r (hm := hm)) hn,
    count_interval (by decide : DRCSymbol.s ≠ .dot) (fun _ _ ↦ read_s (hm := hm)) hn,
    Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have := h.col j
  unfold delta
  omega

theorem weight_encode (τ : PBPSet γ P Q) (hp : P.rowLen 0 ≤ N) (hq : Q.rowLen 0 ≤ N) :
    (encode τ).weight N =
      ((τ.val.P.countSym .r : ℤ) - τ.val.P.countSym .s) +
      ((τ.val.Q.countSym .r : ℤ) - τ.val.Q.countSym .s) := by
  rcases τ with ⟨τ,rfl,rfl,rfl⟩
  rw [Table.weight,sum_add_distrib]
  exact congrArg₂ (· + ·) (read_delta hp (encode ⟨τ,rfl,rfl,rfl⟩).validP)
    (read_delta hq (encode ⟨τ,rfl,rfl,rfl⟩).validQ)

theorem signature_of_weight (τ : PBPSet γ P Q) (σ : PBPSet γ P' Q')
    (hp : P.rowLen 0 ≤ N) (hq : Q.rowLen 0 ≤ N)
    (hp' : P'.rowLen 0 ≤ N) (hq' : Q'.rowLen 0 ≤ N)
    (hc : P.cells.card + Q.cells.card = P'.cells.card + Q'.cells.card)
    (hw : (encode τ).weight N = (encode σ).weight N) :
    τ.val.signature = σ.val.signature := by
  rw [weight_encode τ hp hq,weight_encode σ hp' hq'] at hw
  rcases τ with ⟨τ,rfl,rfl,rfl⟩
  rcases σ with ⟨σ,hσ,rfl,rfl⟩
  simp only [PaintedYoungDiagram.card_eq_sum_countSym] at hc
  simp only at hw
  simp only [PBP.signature,hσ]
  cases τ.γ <;> apply Prod.ext <;> simp only <;> omega

end LayerCuts
