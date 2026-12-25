import CombUnipotent.CountingProof.LayerWeight
import CombUnipotent.CountingProof.SelectedTail

/-!
# Simultaneous changes of primitive pairs for both B labels

The common dots in column j and the height through r in the next
column of Q lie in the same interval. Exchange these two heights.
-/

namespace DualPart.SwapB

open LayerCuts

variable {P Q P' Q' : YoungDiagram} {γ : RootType} {w : PPSet}

@[ext] structure Columns (P Q : YoungDiagram) where
  z : ℕ → ℕ
  t : ℕ → ℕ
  r : ℕ → ℕ
  zero : t 0 ≤ r 0
  left : ∀ j, z j ≤ P.colLen j ∧ P.colLen j ≤ z j + 1
  right : ∀ j, r j ≤ Q.colLen j ∧ Q.colLen j ≤ r j + 1
  mid : ∀ j, t (j+1) ≤ z j ∧ z j ≤ t j ∧ t (j+1) ≤ r (j+1) ∧ r (j+1) ≤ t j

theorem Columns.bounds (A : Columns P Q) (j : ℕ) :
    A.z j ≤ A.t j ∧ A.t j ≤ A.r j ∧ A.r j ≤ Q.colLen j := by
  refine ⟨(A.mid j).2.1,?_,(A.right j).1⟩
  cases j with
  | zero => exact A.zero
  | succ j => exact (A.mid j).2.2.1

theorem format (hb : γ = .Bplus ∨ γ = .Bminus) (T : Table γ P Q) :
    T.left.z = T.right.z ∧ T.left.t = T.right.z ∧ T.left.r = T.right.z ∧
      T.left.c = P.colLen ∧ T.right.c = T.right.r := by
  have hp := T.allowedP
  have hq := T.allowedQ
  rcases hb with rfl | rfl <;> exact
    ⟨T.same, (hp.1 (by decide)).trans T.same,
      (hp.2.1 (by decide)).trans ((hp.1 (by decide)).trans T.same),
      (hp.2.2.2 (by decide)).symm, hq.2.2.1 (by decide)⟩

def ofTable (hb : γ = .Bplus ∨ γ = .Bminus) (T : Table γ P Q) : Columns P Q where
  z := T.right.z
  t := T.right.t
  r := T.right.r
  zero := (T.validQ.col 0).2.1
  left j := by
    have h := T.validP.col j
    obtain ⟨hz,ht,hr,hc,_⟩ := format hb T
    rw [hz,ht,hr,hc] at h
    omega
  right j := by
    have h := T.validQ.col j
    rw [(format hb T).2.2.2.2] at h
    omega
  mid j := ⟨(T.validQ.next j).1, (T.validQ.col j).1, (T.validQ.col (j+1)).2.1,
    (T.validQ.next j).2.1⟩

def toTable (hb : γ = .Bplus ∨ γ = .Bminus) (A : Columns P Q) : Table γ P Q where
  left := ⟨A.z,A.z,A.z,P.colLen⟩
  right := ⟨A.z,A.t,A.r,A.r⟩
  validP := by
    constructor
    · intro j
      simp only
      have := A.left j
      omega
    · intro j
      simp only
      have := A.mid j
      have := A.mid (j+1)
      have := P.colLen_anti j (j+1) (Nat.le_succ j)
      omega
  validQ := by
    constructor
    · intro j
      simp only
      have := A.bounds j
      have := A.right j
      omega
    · intro j
      simp only
      have := A.mid j
      have := A.bounds j
      omega
  allowedP := by rcases hb with rfl|rfl <;> simp [Cuts.Allowed,DRCSymbol.allowed]
  allowedQ := by rcases hb with rfl|rfl <;> simp [Cuts.Allowed,DRCSymbol.allowed]
  same := rfl

theorem to_of (hb : γ = .Bplus ∨ γ = .Bminus) (T : Table γ P Q) :
    toTable hb (ofTable hb T) = T := by
  obtain ⟨hz,ht,hr,hc,hq⟩ := format hb T
  exact Table.ext (Cuts.ext hz.symm ht.symm hr.symm hc.symm) (Cuts.ext rfl rfl rfl hq.symm)

def coords (hb : γ = .Bplus ∨ γ = .Bminus) (P Q : YoungDiagram) :
    PBPSet γ P Q ≃ Columns P Q :=
  (tableEquiv γ P Q).trans ⟨ofTable hb,toTable hb,to_of hb,fun _ ↦ rfl⟩

/-- Columns in P correspond to columns one place to the right in Q. -/
structure Rel (P Q P' Q' : YoungDiagram) (w : PPSet) : Prop where
  head : Q'.colLen 0 = Q.colLen 0
  left : ∀ j, P'.colLen j = if j ∈ w then Q.colLen (j+1) else P.colLen j
  right : ∀ j, Q'.colLen (j+1) = if j ∈ w then P.colLen j else Q.colLen (j+1)

theorem Rel.symm (h : Rel P Q P' Q' w) : Rel P' Q' P Q w where
  head := h.head.symm
  left j := by by_cases hj : j ∈ w <;> simp [h.left,h.right,hj]
  right j := by by_cases hj : j ∈ w <;> simp [h.left,h.right,hj]

def move (h : Rel P Q P' Q' w) (A : Columns P Q) : Columns P' Q' where
  z j := if j ∈ w then A.r (j+1) else A.z j
  t := A.t
  r
    | 0 => A.r 0
    | j+1 => if j ∈ w then A.z j else A.r (j+1)
  zero := A.zero
  left j := by
    rw [h.left]; split
    · exact A.right (j+1)
    · exact A.left j
  right j := by
    cases j with
    | zero => rw [h.head]; exact A.right 0
    | succ j =>
      rw [h.right]
      by_cases hj : j ∈ w
      · simpa only [hj,ite_true] using A.left j
      · simpa only [hj,ite_false] using A.right (j+1)
  mid j := by
    have := A.mid j
    by_cases hj : j ∈ w <;> simp only [hj,ite_true,ite_false] <;> omega

theorem move_move (h : Rel P Q P' Q' w) (A : Columns P Q) :
    move h.symm (move h A) = A := by
  apply Columns.ext
  · funext j
    by_cases hj : j ∈ w <;> simp [move,hj]
  · rfl
  · funext j
    cases j with
    | zero => rfl
    | succ j => by_cases hj : j ∈ w <;> simp [move,hj]

def equiv (hb : γ = .Bplus ∨ γ = .Bminus) (h : Rel P Q P' Q' w) :
    PBPSet γ P Q ≃ PBPSet γ P' Q' :=
  ((coords hb P Q).trans (⟨move h,move h.symm,move_move h,move_move h.symm⟩ :
    Columns P Q ≃ Columns P' Q')).trans (coords hb P' Q').symm

theorem on_shapes (hb : γ = .Bplus ∨ γ = .Bminus) (dp : DualPart) (w : PPSet) :
    Rel (shapes dp γ ∅).1 (shapes dp γ ∅).2 (shapes dp γ w).1 (shapes dp γ w).2 w where
  head := (shapes_first_B dp hb w).trans (shapes_first_B dp hb ∅).symm
  left j := by
    have h := shapes_pair dp γ w j
    have h' := shapes_pair dp γ ∅ j
    rcases hb with rfl | rfl <;> by_cases hj : j ∈ w <;>
      simp [leftSlot,rightSlot,pairHeights,oddRows,hj] at h h' <;> simp [h,h',hj]
  right j := by
    have h := shapes_pair dp γ w j
    have h' := shapes_pair dp γ ∅ j
    rcases hb with rfl | rfl <;> by_cases hj : j ∈ w <;>
      simp [leftSlot,rightSlot,pairHeights,oddRows,hj] at h h' <;> simp [h,h',hj]

end DualPart.SwapB

namespace DualPart.SwapB

open LayerCuts Finset

variable {P Q P' Q' : YoungDiagram} {γ : RootType} {w : PPSet} {N : ℕ}

theorem Rel.card (h : Rel P Q P' Q' w) (hp : P.rowLen 0 ≤ N) (hq : Q.rowLen 0 ≤ N)
    (hp' : P'.rowLen 0 ≤ N) (hq' : Q'.rowLen 0 ≤ N) :
    P.cells.card + Q.cells.card = P'.cells.card + Q'.cells.card := by
  rw [card_cols P hp, card_cols Q (hq.trans (Nat.le_succ _)),card_cols P' hp',
    card_cols Q' (hq'.trans (Nat.le_succ _)),sum_range_succ',sum_range_succ',h.head,
    ← Nat.add_assoc,← Nat.add_assoc,← sum_add_distrib,← sum_add_distrib]
  exact congrArg (· + _) (sum_congr rfl fun j _ ↦ by rw [h.left,h.right]; split <;> omega)

theorem weight (hb : γ = .Bplus ∨ γ = .Bminus) (A : Columns P Q) (hp : P.rowLen 0 ≤ N) :
    (toTable hb A).weight (N+1) =
    (∑ j ∈ range N, ((A.z j : ℤ) + A.r (j+1))) + A.r 0 -
      2 * ∑ j ∈ range (N+1), (A.t j : ℤ) := by
  have hz : A.z N = 0 := Nat.eq_zero_of_le_zero ((A.left N).1.trans (zero_col hp).le)
  calc
    _ = ∑ j ∈ range (N+1), ((A.z j : ℤ) + A.r j - 2 * A.t j) := by
      apply sum_congr rfl
      intro j _
      simp only [toTable,Cuts.delta]; ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,sum_range_succ (fun j ↦ (A.z j : ℤ)),
        sum_range_succ' (fun j ↦ (A.r j : ℤ)),hz,Finset.mul_sum,sum_add_distrib]
      push_cast
      ring

theorem weight_move (hb : γ = .Bplus ∨ γ = .Bminus) (h : Rel P Q P' Q' w)
    (A : Columns P Q) (hp : P.rowLen 0 ≤ N) (hp' : P'.rowLen 0 ≤ N) :
    (toTable hb A).weight (N+1) = (toTable hb (move h A)).weight (N+1) := by
  rw [weight hb A hp,weight hb _ hp']
  have he : ∑ j ∈ range N, ((A.z j : ℤ) + A.r (j+1)) =
      ∑ j ∈ range N, (((move h A).z j : ℤ) + (move h A).r (j+1)) := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ w <;> simp [move,hj,add_comm]
  rw [he]
  rfl

theorem equiv_signature (hb : γ = .Bplus ∨ γ = .Bminus) (h : Rel P Q P' Q' w)
    (τ : PBPSet γ P Q) : (equiv hb h τ).val.signature = τ.val.signature := by
  let N := P.rowLen 0 + Q.rowLen 0 + P'.rowLen 0 + Q'.rowLen 0
  have hp : P.rowLen 0 ≤ N := by unfold N; omega
  have hq : Q.rowLen 0 ≤ N := by unfold N; omega
  have hp' : P'.rowLen 0 ≤ N := by unfold N; omega
  have hq' : Q'.rowLen 0 ≤ N := by unfold N; omega
  symm
  apply signature_of_weight τ (equiv hb h τ) (N := N+1) (by omega) (by omega) (by omega)
    (by omega) (h.card hp hq hp' hq')
  change _ = (encode (decode (toTable hb (move h (ofTable hb (encode τ)))))).weight _
  rw [encode_decode,← weight_move hb h _ hp hp',to_of]

end DualPart.SwapB

namespace DualPart

variable {γ : RootType} {w : PPSet} {dp : DualPart}

/-- The map keeps the label as well as both exponents, without restrictions
on the later pairs. -/
def pairShiftB (hb : γ = .Bplus ∨ γ = .Bminus) (dp : DualPart) (w : PPSet) :
    Paintings dp γ ∅ ≃ Paintings dp γ w :=
  SwapB.equiv hb (SwapB.on_shapes hb dp w)

theorem pairShiftB_signature (hb : γ = .Bplus ∨ γ = .Bminus) (τ : Paintings dp γ ∅) :
    (pairShiftB hb dp w τ).val.signature = τ.val.signature :=
  SwapB.equiv_signature hb (SwapB.on_shapes hb dp w) τ

theorem cardAtSignature_of_equiv {u v : PPSet} (e : Paintings dp γ u ≃ Paintings dp γ v)
    (h : ∀ τ, (e τ).val.signature = τ.val.signature) (pq : ℕ × ℕ) :
    cardAtSignature dp γ u pq = cardAtSignature dp γ v pq := by
  unfold cardAtSignature
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun τ ↦ by simp only [h]))

theorem prop_10_2_B (hb : γ = .Bplus ∨ γ = .Bminus) (dp : DualPart) (w : PPSet)
    (pq : ℕ × ℕ) : cardAtSignature dp γ w pq = cardAtSignature dp γ ∅ pq :=
  (cardAtSignature_of_equiv (pairShiftB hb dp w) (pairShiftB_signature hb) pq).symm

end DualPart
