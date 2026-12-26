import CombUnipotent.JInduction.Moment
import CombUnipotent.Cell.Residual

/-! # A unique least-degree constituent of every signed column test -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols

variable {P Q R : YoungDiagram} {p q : Weyl.Pair} {n h : ℕ}
variable {S : Source} {s : Bool}

def partAt (s : Bool) (p : Weyl.Pair) := if s then p.2 else p.1

def edit (s : Bool) (p : Weyl.Pair) (T : YoungDiagram) : Weyl.Pair :=
  if s then (p.1,T) else (T,p.2)

def raise (s : Bool) (h : ℕ) (p : Weyl.Pair) : Weyl.Pair :=
  edit s p (addRows (partAt s p) (single h))

/-- The column sign, with the odd-coordinate twist on the second side. -/
def cost (s : Bool) (h : ℕ) := 2 * stair h + if s then h else 0

theorem b_raise (s : Bool) (h : ℕ) (p : Weyl.Pair) :
    b (raise s h p) = b p + cost s h := by
  cases s <;> simp [b, cost, raise, edit, partAt, add_moment, addRows_card] <;> omega

theorem prev_degree (ht : P ∈ Source.prior true h (partAt s q)) :
    b (edit s q P) + cost s h ≤ b q ∧
    (b q ≤ b (edit s q P) + cost s h → q = raise s h (edit s q P)) := by
  obtain ⟨hl,he⟩ := prior_minimum ht
  have hc := (Source.mem_prior _ _ _ _ |>.mp ht).1
  obtain ⟨A,B⟩ := q
  cases s <;> simp [partAt, cost, b, raise, edit] at hl he hc ⊢ <;>
    exact ⟨by omega, fun hn ↦ he (by omega)⟩

abbrev test (S : Source) (p : Weyl.Pair) := S.mult p.1 p.2

theorem test_append (S : Source) (s : Bool) (h : ℕ) (q : Weyl.Pair) :
    test (S.append true s h) q =
      ∑ T ∈ Source.prior true h (partAt s q), test S (edit s q T) := by
  cases s
  · exact S.append_left true h q.1 q.2
  · exact S.append_right true h q.1 q.2

/-- Unit multiplicity on p and vanishing at every other label of degree at most b(p). -/
def Peak (S : Source) (p : Weyl.Pair) : Prop :=
  ∀ q : Weyl.Pair, b q ≤ b p → test S q = if q = p then 1 else 0

theorem Peak.one (hs : Peak S p) : test S p = 1 := by
  simpa only [ite_true] using hs p le_rfl

theorem Peak.rank (hs : Peak S p) : p.1.card + p.2.card = S.rank := by
  by_contra h
  exact zero_ne_one ((S.mult_zero _ _ h).symm.trans hs.one)

theorem Peak.lower (hs : Peak S p) (hh : test S q ≠ 0) :
    b p ≤ b q ∧ (b q ≤ b p → q = p) := by
  have he (h : b q ≤ b p) : q = p := by
    by_contra hn
    exact hh ((hs q h).trans (ite_eq_right hn))
  exact ⟨le_of_not_gt fun h ↦ h.ne (congrArg b (he h.le)),he⟩

theorem Peak.append (hs : Peak S p) (s : Bool) (h : ℕ) :
    Peak (S.append true s h) (raise s h p) := by
  intro q hq
  rw [b_raise] at hq
  rw [test_append]
  by_cases he : q = raise s h p
  · subst q
    have ht : partAt s p ∈ Source.prior true h (partAt s (raise s h p)) := by
      cases s <;> exact prior_top _ _
    rw [ite_eq_left rfl, sum_eq_single_of_mem _ ht]
    · have : edit s (raise s h p) (partAt s p) = p := by cases s <;> rfl
      rw [this, hs.one]
    · intro T hT hn
      have hl := (prev_degree hT).1
      have he : edit s (raise s h p) T ≠ p := fun hq ↦ hn
        ((show T = partAt s (edit s (raise s h p) T) by cases s <;> rfl).trans
          (congrArg (partAt s) hq))
      rw [hs _ (by omega), ite_eq_right he]
  · rw [ite_eq_right he]
    refine sum_eq_zero fun T hT ↦ ?_
    obtain ⟨hl,hu⟩ := prev_degree hT
    rw [hs _ (by omega), ite_eq_right]
    intro heq
    rw [heq] at hu
    exact he (hu hq)

theorem paired_zero : Peak (Source.paired 0) (⊥,⊥) := by
  rintro ⟨P,Q⟩ _
  simp only [test, Source.mult_paired, Symbols.empty_card, Prod.mk.injEq]
  by_cases hp : P = ⊥ <;> simp [hp, eq_comm]

/-- Build tests by appending one signed column at a time, starting at rank zero. -/
inductive Columns : Source → Weyl.Pair → Prop where
  | start : Columns (Source.paired 0) (⊥,⊥)
  | step {S : Source} {p : Weyl.Pair} (prev : Columns S p) (s : Bool) (h : ℕ) :
      Columns (S.append true s h) (raise s h p)

theorem Columns.peak (hc : Columns S p) : Peak S p := by
  induction hc with
  | start => exact paired_zero
  | step _ s h ih => exact ih.append s h

theorem Columns.fill (hc : Columns S p) (hs : partAt s p = ⊥)
    {xs : DualPart} (hx : xs.SortedGE) : ∃ T, Columns T (edit s p (diagram xs hx)) := by
  induction xs with
  | nil =>
    have he : diagram [] hx = ⊥ := by
      apply Pieri.rows_ext
      intro i
      rw [row_diagram, empty_len]
      rfl
    rw [he, ← hs, show edit s p (partAt s p) = p by cases s <;> rfl]
    exact ⟨S,hc⟩
  | cons h xs ih =>
    have hy := (sorted_cons.mp hx).2
    obtain ⟨T,ht⟩ := ih hy
    have he : diagram (h :: xs) hx = addRows (diagram xs hy) (single h) := by
      apply Pieri.rows_ext
      intro i
      rw [row_diagram, width_cons, addRows_row, row_diagram, single_row]
    rw [he]
    exact ⟨T.append true s h, by cases s <;> exact ht.step _ _⟩

theorem Columns.fillDiagram (hc : Columns S p) (hs : partAt s p = ⊥)
    (P : YoungDiagram) : ∃ T, Columns T (edit s p P) := by
  simpa only [diagram, YoungDiagram.ofColLens_colLens] using hc.fill hs P.colLens_sorted

theorem columns_exist (p : Weyl.Pair) : ∃ S, Columns S p := by
  obtain ⟨T,ht⟩ := Columns.start.fillDiagram (s := false) rfl p.1
  exact ht.fillDiagram (s := true) rfl p.2

def source (p : Weyl.Pair) := (columns_exist p).choose

theorem built (p : Weyl.Pair) : Columns (source p) p := (columns_exist p).choose_spec

end BMSZ.Counting.JInduction
