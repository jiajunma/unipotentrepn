import CombUnipotent.CountingProof.PieriQuaternionic

/-! # Converting the two vertical strips to finite column data -/

namespace BMSZ.Counting.Pieri
open Quaternionic

variable {P Q T : YoungDiagram} {n : ℕ}

def Bound (n : ℕ) (P : YoungDiagram) : Prop := ∀ j, n ≤ j → P.colLen j = 0

theorem Bound.succ (h : Bound n P) : Bound (n+1) P := fun j hj ↦ h j (by omega)

theorem Bound.of_vertical (h : Bound n Q) (hv : Vertical P Q) : Bound n P :=
  fun j hj ↦ Nat.eq_zero_of_le_zero (((vertical_iff.mp hv j).2).trans_eq (h j hj))

theorem Bound.card (h : Bound n P) :
    P.card = ∑ j : Fin n, P.colLen j.val := by
  have hw : P.rowLen 0 ≤ n := by
    by_contra! hn
    rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,h n le_rfl] at hn
    exact Nat.lt_irrefl _ hn
  rw [YoungDiagram.card,LayerCuts.card_cols _ hw,Fin.sum_univ_eq_sum_range P.colLen]

theorem Bound.ext {Q : YoungDiagram} (h : Bound n P) (g : Bound n Q)
    (he : ∀ j : Fin n, P.colLen j.val = Q.colLen j.val) : P = Q := by
  apply Chain.col_inj
  funext j
  by_cases hj : j < n
  · exact he ⟨j,hj⟩
  · rw [h j (by omega),g j (by omega)]

theorem vertical_finite (ha : Bound n P) (hb : Bound (n+1) Q)
    (h : ∀ i : Fin n, Q.colLen (i.val+1) ≤ P.colLen i.val ∧ P.colLen i.val ≤ Q.colLen i.val) :
    Vertical P Q := by
  rw [vertical_iff]
  intro i
  by_cases hi : i < n
  · exact h ⟨i,hi⟩
  · rw [ha _ (by omega),hb _ (by omega)]
    exact ⟨le_rfl,Nat.zero_le _⟩

theorem vertical_pair (h : Vertical P Q) {i j : ℕ} (hij : i < j) : Q.colLen j ≤ P.colLen i :=
  (Q.colLen_anti _ _ hij).trans (vertical_iff.mp h i).1

def extend (t : Fin n → ℕ) (i : ℕ) := if hi : i < n then t ⟨i,hi⟩ else 0

theorem extend_anti {t : Fin n → ℕ} (ht : Antitone t) : Antitone (extend t) := by
  intro i j he
  unfold extend
  split_ifs with hj hi
  · exact ht he
  · omega
  all_goals exact Nat.zero_le _

/-- The largest possible middle diagram is Q in both rules. -/
def middle (Q : YoungDiagram) (t : Fin n → ℕ) (ht : Antitone t) :=
  Bad.cut Q (extend t) (extend_anti ht)

variable {t : Fin n → ℕ} {ht : Antitone t}

theorem middle_col (h : ∀ i : Fin n, t i ≤ Q.colLen i.val) (i : Fin n) :
    (middle Q t ht).colLen i.val = t i := by
  have hi : extend t i.val = t i := dite_eq_left i.isLt
  exact (Bad.cut_col (extend_anti ht) (hi.trans_le (h i))).trans hi

theorem middle_bound (Q : YoungDiagram) (ht : Antitone t) : Bound n (middle Q t ht) := by
  intro j hj
  have he : extend t j = 0 := dite_eq_right (not_lt_of_ge hj)
  exact (Bad.cut_col (extend_anti ht) (he.trans_le (Nat.zero_le _))).trans he

theorem next_le (hq : Bound n Q) (h : ∀ i j : Fin n, i < j → Q.colLen j.val ≤ P.colLen i.val)
    (i : Fin n) : Q.colLen (i.val+1) ≤ P.colLen i.val := by
  by_cases hi : i.val+1 < n
  · exact h i ⟨i.val+1,hi⟩ (Nat.lt_succ_self _)
  · rw [hq _ (le_of_not_gt hi)]
    exact Nat.zero_le _

def columns (P : YoungDiagram) (n : ℕ) (i : Fin n) := P.colLen i.val
def later (P : YoungDiagram) (n : ℕ) (i : Fin n) := P.colLen (i.val+1)

theorem front (P : YoungDiagram) (i : Fin n) :
    leftD (P.colLen 0) (later P n) i = P.colLen i.val := by
  obtain ⟨i,hi⟩ := i
  cases i <;> rfl

abbrev CData (P Q : YoungDiagram) (n : ℕ) := CStar (columns P n) (columns Q n)
abbrev DData (P Q : YoungDiagram) (n : ℕ) := DStar (P.colLen 0) (later P n) (columns Q n)

def readC (n : ℕ) (t : MiddleC P Q) : CData P Q n where
  t := columns t.val n
  lo i := (vertical_iff.mp t.prop.1 i.val).2
  hi i := (vertical_iff.mp t.prop.2 i.val).2
  s_strip _ _ hij := vertical_pair t.prop.1 hij
  r_strip _ _ hij := vertical_pair t.prop.2 hij

def readD (n : ℕ) (t : MiddleD P Q) : DData P Q n where
  t := columns t.val n
  left i := ((vertical_iff.mp t.prop.1 i.val).2).trans_eq (front P i).symm
  right i := (vertical_iff.mp t.prop.2 i.val).2
  s_strip i := (vertical_iff.mp t.prop.1 i.val).1
  r_strip _ _ hij := vertical_pair t.prop.2 hij

theorem c_anti (a : CData P Q n) : Antitone a.t := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hl|rfl
  · exact (a.s_strip i j hl).trans (a.lo i)
  · exact le_rfl

theorem d_anti (a : DData P Q n) : Antitone a.t := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hl|rfl
  · exact (a.right j).trans (a.r_strip i j hl)
  · exact le_rfl

theorem add_right (hq : Bound n Q) (ht : Antitone t)
    (h : ∀ i, t i ≤ Q.colLen i.val) (hr : ∀ i j, i < j → Q.colLen j.val ≤ t i) :
    Vertical (middle Q t ht) Q :=
  vertical_finite (middle_bound Q ht) hq.succ fun i ↦
    ⟨next_le hq (fun i j hij ↦ (hr i j hij).trans_eq (middle_col h i).symm) i,
      (middle_col h i).trans_le (h i)⟩

def buildC (hp : Bound n P) (hq : Bound n Q) (a : CData P Q n) : MiddleC P Q :=
  ⟨middle Q a.t (c_anti a),
    vertical_finite hp (middle_bound Q (c_anti a)).succ fun i ↦
      ⟨next_le (middle_bound Q (c_anti a)) (fun i j hij ↦
        (middle_col a.hi j).trans_le (a.s_strip i j hij)) i,
        (a.lo i).trans_eq (middle_col a.hi i).symm⟩,
    add_right hq (c_anti a) a.hi a.r_strip⟩

def buildD (hp : Bound (n+1) P) (hq : Bound n Q) (a : DData P Q n) : MiddleD P Q :=
  ⟨middle Q a.t (d_anti a),
    vertical_finite (middle_bound Q (d_anti a)) hp fun i ↦
      ⟨(a.s_strip i).trans_eq (middle_col a.right i).symm,
        (middle_col a.right i).trans_le ((a.left i).trans_eq (front P i))⟩,
    add_right hq (d_anti a) a.right a.r_strip⟩

def dataC (hp : Bound n P) (hq : Bound n Q) : MiddleC P Q ≃ CData P Q n where
  toFun := readC n
  invFun := buildC hp hq
  left_inv t := Subtype.ext ((middle_bound Q (c_anti (readC n t))).ext (hq.of_vertical t.prop.2)
    (fun i ↦ middle_col (readC n t).hi i))
  right_inv a := CStar.ext (funext fun i ↦ middle_col (ht := c_anti a) a.hi i)

def dataD (hp : Bound (n+1) P) (hq : Bound n Q) : MiddleD P Q ≃ DData P Q n where
  toFun := readD n
  invFun := buildD hp hq
  left_inv t := Subtype.ext ((middle_bound Q (d_anti (readD n t))).ext (hq.of_vertical t.prop.2)
    (fun i ↦ middle_col (readD n t).right i))
  right_inv a := DStar.ext (funext fun i ↦ middle_col (ht := d_anti a) a.right i)

end BMSZ.Counting.Pieri
