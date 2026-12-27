import CombUnipotent.CountingProof.LegacyTag
import CombUnipotent.CountingProof.LayerWeight

/-! # A coordinate exchange on B paintings

Reflect the intermediate column heights between the two vertical strips
s and r and change the exterior label. The two overlaps at adjacent
columns cancel in the sum of the changes of weight.
-/

namespace BMSZ.Counting.LegacyTag
open DualPart Orbit SignatureCounts Cells Pieri LayerCuts

variable {P Q : YoungDiagram} {z : Signs} {xs : DualPart} {w : PPSet}

namespace Exchange
variable {a : Cuts} {n : ℕ → ℕ}

def overlap (a : Cuts) : ℕ → ℕ
  | 0 => 0
  | j+1 => a.r (j+1) - a.z j

def reflect (a : Cuts) : Cuts where
  z := a.z
  t j := a.z j + overlap a (j+1) + (a.r j - overlap a j - a.t j)
  r := a.r
  c := a.c

theorem bounds (h : a.Valid n) (j : ℕ) :
    a.z j + overlap a (j+1) ≤ a.t j ∧ a.t j + overlap a j ≤ a.r j := by
  have hc := h.col j
  have hn := h.next j
  cases j with
  | zero => simp only [overlap]; omega
  | succ j =>
    have := h.next j
    simp only [overlap]
    omega

theorem valid (h : a.Valid n) : (reflect a).Valid n where
  col j := by
    have hc := h.col j
    have hb := bounds h j
    dsimp only [reflect]
    omega
  next j := by
    have hc := h.next j
    have hb := bounds h j
    have ha := bounds h (j+1)
    simp only [reflect,overlap] at hb ha ⊢
    omega

theorem twice (h : a.Valid n) : reflect (reflect a) = a := by
  refine Cuts.ext rfl ?_ rfl rfl
  funext j
  have hb := bounds h j
  have hr : overlap (reflect a) = overlap a := by funext i; cases i <;> rfl
  change a.z j + overlap (reflect a) (j+1) +
    (a.r j - overlap (reflect a) j - (reflect a).t j) = _
  rw [hr]
  dsimp only [reflect]
  omega

theorem delta_sum (h : a.Valid n) (N : ℕ) :
    (∑ j ∈ Finset.range N, (reflect a).delta j) + (∑ j ∈ Finset.range N, a.delta j) =
      -2 * (overlap a N : ℤ) := by
  induction N with
  | zero => simp [overlap]
  | succ N ih =>
    have he : (reflect a).delta N + a.delta N =
        2 * (overlap a N : ℤ) - 2 * (overlap a (N+1) : ℤ) := by
      have := bounds h N
      dsimp only [Cuts.delta,reflect]
      omega
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega

def tables (P Q : YoungDiagram) : Table .Bplus P Q ≃ Table .Bminus P Q where
  toFun t := ⟨t.left,reflect t.right,t.validP,valid t.validQ,t.allowedP,
    ⟨fun h ↦ (h (by decide)).elim,fun h ↦ (h (by decide)).elim,
      t.allowedQ.2.2.1,t.allowedQ.2.2.2⟩,t.same⟩
  invFun t := ⟨t.left,reflect t.right,t.validP,valid t.validQ,t.allowedP,
    ⟨fun h ↦ (h (by decide)).elim,fun h ↦ (h (by decide)).elim,
      t.allowedQ.2.2.1,t.allowedQ.2.2.2⟩,t.same⟩
  left_inv t := Table.ext rfl (twice t.validQ)
  right_inv t := Table.ext rfl (twice t.validQ)

theorem weight_neg (t : Table .Bplus P Q) {N : ℕ} (hq : Q.rowLen 0 ≤ N) :
    (tables P Q t).weight N + t.weight N = 0 := by
  have hl (j : ℕ) : t.left.delta j = 0 := by
    have h₁ := t.allowedP.1 (by decide)
    have h₂ := t.allowedP.2.1 (by decide)
    rw [Cuts.delta,h₂,h₁]
    omega
  have hz : overlap t.right N = 0 := by
    have hc := t.validQ.col N
    have he := zero_col hq
    cases N <;> simp only [overlap]
    omega
  change (∑ j ∈ Finset.range N, (t.left.delta j + (reflect t.right).delta j)) + _ = _
  simp only [Table.weight,hl,zero_add,delta_sum t.validQ,hz]
  simp

def exchange (P Q : YoungDiagram) : PBPSet .Bplus P Q ≃ PBPSet .Bminus P Q :=
  ((LayerCuts.tableEquiv _ _ _).trans (tables P Q)).trans (LayerCuts.tableEquiv _ _ _).symm

theorem exchange_signature (a : PBPSet .Bplus P Q) :
    (exchange P Q a).val.signature = a.val.signature.swap := by
  let b := exchange P Q a
  let N := max (P.rowLen 0) (Q.rowLen 0)
  have hp : P.rowLen 0 ≤ N := le_max_left _ _
  have hq : Q.rowLen 0 ≤ N := le_max_right _ _
  have ht : encode b = tables P Q (encode a) := encode_decode _
  have hd := weight_neg (encode a) hq
  rw [← ht,weight_encode a hp hq,weight_encode b hp hq] at hd
  have hc : a.val.P.shape.cells.card + a.val.Q.shape.cells.card =
      b.val.P.shape.cells.card + b.val.Q.shape.cells.card := by
    rw [a.property.2.1,a.property.2.2,b.property.2.1,b.property.2.2]
  simp only [PaintedYoungDiagram.card_eq_sum_countSym] at hc
  change b.val.signature = a.val.signature.swap
  simp [PBP.signature,a.property.1,b.property.1,Prod.swap]
  omega

end Exchange

def exchangeAt (P Q : YoungDiagram) (z : Signs) :
    At .Bplus P Q z ≃ At .Bminus P Q z.swap := by
  refine (ordinaryAt _ _ _ _).symm.trans (Equiv.trans ?_ (ordinaryAt _ _ _ _))
  apply (Exchange.exchange P Q).subtypeEquiv
  intro a
  rw [Exchange.exchange_signature]
  simp

def swapBoth (P Q : YoungDiagram) (z : Signs) :
    Both P Q z ≃ Both P Q z.swap :=
  (Equiv.sumCongr (exchangeAt P Q z) (exchangeAt P Q z.swap).symm).trans
    (Equiv.sumComm _ _)

theorem terms_swap (xs : DualPart) (w : PPSet) (z : Signs) :
    coeff (termsB xs w) z = coeff (termsB xs w) z.swap := by
  rw [← card_both,← card_both]
  exact Nat.card_congr (swapBoth _ _ _)

/-- The reported representative of an unordered signature of odd total. -/
def normalize (z : Signs) : Signs := if z.1 % 2 = 0 then z else z.swap

theorem normalize_even (hz : (z.1 + z.2) % 2 = 1) : (normalize z).1 % 2 = 0 := by
  by_cases he : z.1 % 2 = 0
  · rw [normalize,ite_eq_left he]
    exact he
  · rw [normalize,ite_eq_right he]
    change z.2 % 2 = 0
    omega

theorem row_normalized (xs : DualPart) (w : PPSet) (hz : (z.1 + z.2) % 2 = 1) :
    Nat.card (Row xs w (normalize z)) = coeff (termsB xs w) z := by
  rw [row_count,ite_eq_left (normalize_even hz),normalize]
  split
  · rfl
  · exact (terms_swap xs w z).symm

theorem table_normalized (h : OrbitInput xs .Bplus) (hz : (z.1 + z.2) % 2 = 1) :
    Nat.card (TableAt xs (normalize z)) = goodCount xs .B z := by
  rw [table_count h,ite_eq_left (normalize_even hz),goodCount,goodCount]
  change _ * coeff (termsB xs ∅) (normalize z) = _ * coeff (termsB xs ∅) z
  rw [normalize]
  split
  · rfl
  · rw [← terms_swap]

end BMSZ.Counting.LegacyTag
