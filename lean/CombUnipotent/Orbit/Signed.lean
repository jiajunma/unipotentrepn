import CombUnipotent.Orbit.Doubling
import CombUnipotent.MYD.Multiplicity

/-!
# Signed Young diagrams and the moment map

Definition 9.1 and the calculation in Lemma 9.2. The list is indexed by
row length minus one, just as in ILS. A final group of zero rows has no
effect on the associated function on positive lengths.
-/

namespace BMSZ.Orbit
open BMSZ.Analysis (Kind)

abbrev Signs := ℕ × ℕ
abbrev SYD := List Signs

def bothEven (a : Signs) : Prop := a.1 % 2 = 0 ∧ a.2 % 2 = 0

instance (a : Signs) : Decidable (bothEven a) := by unfold bothEven; infer_instance

def RowOK (s : Kind) (a : Signs) : Prop :=
  if oddFree s then quaternionic s → bothEven a else a.1 = a.2

theorem ok_zero (s : Kind) : RowOK s (0, 0) := by
  simp [RowOK, bothEven]

theorem parity_cons (o : Bool) (x : ℕ) (xs : DualPart) :
    Parity o (x :: xs) ↔ Parity (!o) xs ∧ (o = false → x % 2 = first xs % 2) := by
  cases o
  · cases xs <;> simp [Parity, DualPart.PairParity, and_comm]
  · simp [Parity]

namespace SYD

variable {E F : SYD} {a b : Signs} {s : Kind}

/-- Multiplicities of the signed rows of length i+1. -/
def value (E : SYD) (i : ℕ) := E.getD i (0,0)

def hd (E : SYD) := value E 0

/-- The two row conditions alternate as one passes to the naive descent. -/
def Typed (s : Kind) : SYD → Prop
  | [] => True
  | a :: E => RowOK s a ∧ Typed s.dual E

def rows : SYD → ℕ
  | [] => 0
  | a :: E => a.1 + a.2 + rows E

def cols : SYD → DualPart
  | [] => []
  | a :: E => rows (a :: E) :: cols E

/-- Signature of the first column. -/
def fc : SYD → Signs
  | [] => (0,0)
  | a :: E => (a.1 + (fc E).2, a.2 + (fc E).1)

/-- Signature of all boxes. -/
def sig : SYD → Signs
  | [] => (0,0)
  | a :: E => (a.1 + (sig E).1 + (fc E).2, a.2 + (sig E).2 + (fc E).1)

@[simp] theorem hd_cons (a : Signs) (E : SYD) : hd (a :: E) = a := rfl
@[simp] theorem hd_nil : hd [] = (0,0) := rfl
@[simp] theorem value_zero (E : SYD) : value E 0 = hd E := rfl
@[simp] theorem value_succ (E : SYD) (i : ℕ) : value E (i+1) = value E.tail i := by
  cases E <;> rfl
@[simp] theorem first_cols (E : SYD) : first (cols E) = rows E := by cases E <;> rfl
@[simp] theorem tail_cols (E : SYD) : (cols E).tail = cols E.tail := by cases E <;> rfl
@[simp] theorem second_cols (E : SYD) : second (cols E) = rows E.tail := by
  rw [← first_tail, tail_cols, first_cols]

theorem rows_split (E : SYD) : rows E = (hd E).1 + (hd E).2 + rows E.tail := by
  cases E <;> rfl

theorem sig_split (E : SYD) :
    sig E = ((hd E).1 + (sig E.tail).1 + (fc E.tail).2,
      (hd E).2 + (sig E.tail).2 + (fc E.tail).1) := by cases E <;> rfl

theorem Typed.tail (h : Typed s E) : Typed s.dual E.tail := by
  cases E
  · trivial
  · exact h.2

theorem Typed.head (h : Typed s E) : RowOK s (hd E) := by
  cases E
  · exact ok_zero _
  · exact h.1

theorem sorted (E : SYD) : (cols E).SortedGE := by
  induction E with
  | nil => exact List.Pairwise.nil.sortedGE
  | cons a E ih =>
    rw [cols, sorted_cons, first_cols, rows]
    exact ⟨Nat.le_add_left _ _, ih⟩

theorem Typed.rows_even (h : Typed s E) (hq : quaternionic s) : rows E % 2 = 0 := by
  induction E generalizing s with
  | nil => rfl
  | cons a E ih =>
    have ht := ih h.2 (by simpa using hq)
    have ha := h.1
    rw [rows]
    simp only [RowOK, hq, true_implies, bothEven] at ha
    split at ha <;> omega

theorem RowOK.even_count (h : RowOK s a) (ho : orthogonal s = false) :
    (a.1 + a.2) % 2 = 0 := by
  cases s <;> simp [orthogonal, RowOK, oddFree, quaternionic, bothEven] at ho h <;> omega

/-- Every signed diagram has an admissible underlying complex partition. -/
theorem Typed.partition (h : Typed s E) : Partition (orthogonal s) (cols E) := by
  refine ⟨sorted E, ?_⟩
  induction E generalizing s with
  | nil => simp [cols, Parity, DualPart.PairParity]
  | cons a E ih =>
    have ht := ih h.2
    rw [orthogonal_dual] at ht
    rw [cols, parity_cons, rows, first_cols]
    refine ⟨ht, fun ho ↦ ?_⟩
    have := RowOK.even_count h.1 ho
    omega

theorem fc_total (E : SYD) : (fc E).1 + (fc E).2 = rows E := by
  induction E with
  | nil => rfl
  | cons a E ih => simp only [fc, rows]; omega

theorem sig_total (E : SYD) : (sig E).1 + (sig E).2 = (cols E).sum := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    have := fc_total E
    simp only [sig, cols, List.sum_cons, rows]
    omega

theorem sig_pair (a b : Signs) (E : SYD) :
    sig (a :: b :: E) = (a.1 + b.1 + b.2 + rows E + (sig E).1,
      a.2 + b.1 + b.2 + rows E + (sig E).2) := by
  have := fc_total E
  simp only [sig, fc, Prod.mk.injEq]
  omega

theorem Typed.balanced {E : SYD} (h : Typed s E) (ho : oddFree s = false) :
    (sig E).1 = (sig E).2 := by
  have ha := h.head
  simp only [RowOK, ho, Bool.false_eq_true, ite_false] at ha
  match E with
  | [] => rfl
  | [a] => simpa [sig, fc] using ha
  | a :: b :: E =>
    have ht := h.2.2
    rw [dual_dual] at ht
    rw [sig_pair, show a.1 = a.2 from ha, Typed.balanced ht ho]

theorem Typed.free_difference (h : Typed s E) (ho : oddFree s) :
    (sig E).1 + (fc E).2 = (sig E).2 + (fc E).1 := by
  cases E with
  | nil => rfl
  | cons a E =>
    have := h.tail.balanced (by simp [ho])
    simp only [List.tail_cons] at this
    simp only [sig, fc]
    omega

/-- Agreement with the existing marked-diagram formula for (9.11). -/
theorem unmark_fc (E : ILS) :
    E.firstColSign = (↑(fc E.unmark).1, ↑(fc E.unmark).2) := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    rw [ILS.firstColSign_cons, ih]
    simp [ILS.unmark, fc]

theorem unmark_sig (E : ILS) :
    E.sign = (↑(sig E.unmark).1, ↑(sig E.unmark).2) := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    let u : ℤ × ℤ := (x.1.natAbs, x.2.natAbs)
    have hh : ILS.sign (x :: E) = ILS.sign (u :: E) := by
      rw [ILS.sign_eq_signAux, ILS.sign_eq_signAux]
      exact ILS.signAux_of_unmark (by simp only [ILS.unmark, List.map_cons, u, Int.natAbs_natCast]) _
    rw [hh, ILS.sign_cons_nonneg u E (by simp [u]) (by simp [u]), ih, unmark_fc]
    simp [u, ILS.unmark, sig]

end SYD

variable {s : Kind} {a b : Signs}

theorem RowOK.add (ha : RowOK s a) (hb : RowOK s b) : RowOK s (a + b) := by
  simp only [RowOK, Prod.fst_add, Prod.snd_add, bothEven] at *
  split_ifs at * <;> first | omega | intro hq; specialize ha hq; specialize hb hq; omega

theorem RowOK.sub (ha : RowOK s a) (hb : RowOK s b) : RowOK s (a - b) := by
  simp only [RowOK, Prod.fst_sub, Prod.snd_sub, bothEven] at *
  split_ifs at * <;> first | omega | intro hq; specialize ha hq; specialize hb hq; omega

namespace SYD

variable {E : SYD}

theorem Typed.signature {E : SYD} (h : Typed s E) : RowOK s (sig E) := by
  by_cases ho : oddFree s
  · rw [RowOK, ite_eq_left ho]
    intro hq
    match E with
    | [] => exact ⟨rfl,rfl⟩
    | [a] =>
      have ha := h.1
      simp [RowOK, ho, hq] at ha
      simpa [sig, fc] using ha
    | a :: b :: E =>
      have ha := h.1
      have hb := h.2.1
      have he := h.2.2
      rw [dual_dual] at he
      have ih := Typed.signature he
      have hr := he.rows_even hq
      simp [RowOK, ho, hq, bothEven] at ha hb ih
      simp only [sig_pair, bothEven]
      omega
  · exact (ite_eq_right ho : RowOK s (sig E) = _).mpr (h.balanced (by simpa using ho))

/-- Recover the signed row counts from the adjacent column difference. -/
theorem row_count (E : SYD) (i : ℕ) :
    (value E i).1 + (value E i).2 =
      (cols E).getD i 0 - (cols E).getD (i+1) 0 := by
  induction i generalizing E with
  | zero =>
    change (hd E).1 + (hd E).2 = first (cols E) - second (cols E)
    rw [first_cols, second_cols, rows_split E]
    omega
  | succ i ih =>
    rw [value_succ, ih, ← tail_cols]
    cases cols E <;> rfl

theorem row_count_diagram (E : SYD) (i : ℕ) :
    (diagram (cols E) (sorted E)).rowLens.count (i + 1) =
      (value E i).1 + (value E i).2 := by
  rw [YoungDiagram.row_count_eq_columns, column_diagram, column_diagram, row_count]

/-- Add a group of signed rows of length one. -/
def augment (a : Signs) : SYD → SYD
  | [] => if a = (0,0) then [] else [a]
  | x :: E => (a + x) :: E

@[simp] theorem hd_augment (a : Signs) (E : SYD) : hd (augment a E) = a + hd E := by
  cases E with
  | nil => simp [augment]; split <;> simp_all
  | cons _ _ => rfl

@[simp] theorem tail_augment (a : Signs) (E : SYD) : (augment a E).tail = E.tail := by
  cases E with
  | nil => simp [augment]; split <;> rfl
  | cons _ _ => rfl

theorem sig_augment (a : Signs) (E : SYD) : sig (augment a E) = a + sig E := by
  rw [sig_split (augment a E), hd_augment, tail_augment, sig_split E]
  ext <;> simp <;> omega

theorem cols_augment (a : Signs) (E : SYD) :
    cols (augment a E) = DualPart.addFirst (a.1 + a.2) (cols E) := by
  cases E with
  | nil =>
    simp only [augment, cols, DualPart.addFirst]
    split_ifs <;> simp_all [cols, rows, Prod.ext_iff]
  | cons b E =>
    simp only [augment, cols, rows, Prod.fst_add, Prod.snd_add, DualPart.addFirst_cons,
      List.cons.injEq, and_true]
    omega

theorem Typed.augment_ok (h : Typed s E) (ha : RowOK s a) : Typed s (augment a E) := by
  cases E with
  | nil => simp [augment]; split <;> simp [Typed, ha]
  | cons _ _ => exact ⟨ha.add h.1, h.2⟩

/-- Coordinatewise inequality in (9.14) and the formula in Lemma 9.2. -/
def descend? (E : SYD) (t : Signs) : Option SYD :=
  if sig E.tail ≤ t then some (augment (t - sig E.tail) E.tail) else none

theorem descend_some (E : SYD) (t : Signs) :
    (descend? E t).isSome ↔ sig E.tail ≤ t := by simp [descend?]

theorem descend_spec {t : Signs} {F : SYD} (h : Typed s E) (ht : RowOK s.dual t)
    (hf : descend? E t = some F) :
    Typed s.dual F ∧ sig F = t ∧
    hd F = (t - sig E.tail) + value E 1 ∧ F.tail = E.tail.tail ∧
    cols F = DualPart.momentDescent (cols E) (t.1 + t.2) := by
  unfold descend? at hf
  split at hf
  · rename_i hl
    cases Option.some.inj hf
    refine ⟨h.tail.augment_ok (ht.sub h.tail.signature), ?_, ?_, tail_augment _ _, ?_⟩
    · rw [sig_augment]
      exact Prod.ext (Nat.sub_add_cancel hl.1) (Nat.sub_add_cancel hl.2)
    · rw [hd_augment, value_succ, value_zero]
    · have hs := sig_total E.tail
      rw [cols_augment, DualPart.momentDescent, tail_cols]
      congr 1
      simp only [Prod.fst_sub, Prod.snd_sub]
      obtain ⟨_,_⟩ := hl
      omega
  · contradiction

theorem not_Cstar_two (E : SYD) (h : Typed .Cstar E) : cols E ≠ [1,1] := by
  have hh := h.rows_even rfl
  rw [← first_cols] at hh
  intro he
  simp [he] at hh

end SYD
/-- The two painting labels B⁺ and B⁻ have the same underlying group type. -/
def ordinary : RootType → Kind
  | .Bplus | .Bminus => .B
  | .C => .C
  | .D => .D
  | .M => .M

@[simp] theorem ordinary_dual (γ : RootType) : ordinary γ.dualDescent = (ordinary γ).dual := by
  cases γ <;> rfl

/-- Forgetting marks in (11.1) respects Definition 9.1. -/
theorem SYD.unmark_typed {E : ILS} {γ : RootType} (h : E.ValidFor γ) :
    Typed (ordinary γ) E.unmark := by
  induction E generalizing γ with
  | nil => trivial
  | cons x E ih =>
    constructor
    · have eq (hs : ILS.IsSymplectic (x :: E)) : x.1.natAbs = x.2.natAbs :=
        congrArg Int.natAbs (hs 0 (by simp) rfl).1
      cases γ <;> simp [RowOK, ordinary, oddFree, quaternionic] <;> exact eq h
    · rw [← ordinary_dual]
      apply ih
      have so (hh : ILS.IsSymplectic (x :: E)) : ILS.IsOrthogonal E :=
        fun i hi he ↦ hh (i+1) (by simp [hi]) (by omega)
      have os (hh : ILS.IsOrthogonal (x :: E)) : ILS.IsSymplectic E :=
        fun i hi he ↦ hh (i+1) (by simp [hi]) (by omega)
      cases γ <;> first | exact so h | exact os h

end BMSZ.Orbit
