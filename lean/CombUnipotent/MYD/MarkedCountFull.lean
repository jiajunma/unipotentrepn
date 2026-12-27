import CombUnipotent.MYD.MarkedCount
import CombUnipotent.MYD.FixedFormCount

/-! # The full BV dual and comparison of the marked and painting counts

The marked diagram program takes arbitrary dual partitions. Only the
comparison with the painting programs uses quasi-distinction and good parity.
-/

namespace BMSZ.MarkedCount
open Analysis (Kind)
open DualPart Orbit
open Counting (root Form Branch)

variable {dp xs ys : DualPart} {s : Kind} {γ : RootType} {z : Signs}

private theorem dense_zero (h : ∀ i, xs.getD i 0 = 0) (γ : RootType) (i : ℕ) :
    xs.sum = 0 ∧ dense γ xs i = [1] := by
  induction xs generalizing γ i with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : x = 0 := h 0
    have ht (j : ℕ) : xs.getD j 0 = 0 := h (j + 1)
    obtain ⟨hs, hd⟩ := ih ht γ.dualDescent (i + 1)
    have hp : rowPairs γ 0 0 = [(0, 0)] := by cases γ <;> rfl
    have hw : weight i (0, 0) = (0, 0) := by simp [weight, ILS.signRow]
    rw [List.sum_cons, hx, hs, dense, hd, show first xs = 0 from ht 0, hp,
      List.map_cons, hw]
    exact ⟨rfl, rfl⟩

theorem dense_congr (h : ∀ j, xs.getD j 0 = ys.getD j 0) (γ : RootType) (i : ℕ) :
    xs.sum = ys.sum ∧ dense γ xs i = dense γ ys i := by
  induction xs generalizing ys γ i with
  | nil =>
    obtain ⟨hs, hd⟩ := dense_zero (xs := ys) (fun j ↦ (h j).symm) γ i
    exact ⟨hs.symm, hd.symm⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact dense_zero (xs := x :: xs) h γ i
    | cons y ys =>
      have hx : x = y := h 0
      have ht (j : ℕ) : xs.getD j 0 = ys.getD j 0 := h (j + 1)
      obtain ⟨hs, hd⟩ := ih ht γ.dualDescent (i + 1)
      rw [List.sum_cons, List.sum_cons, hx, hs, dense, dense,
        show first xs = first ys from ht 0, hd]
      exact ⟨rfl, rfl⟩

/-- The collapse algorithm may leave trailing zero columns. -/
theorem forColumns_congr (h : ∀ j, xs.getD j 0 = ys.getD j 0) (γ : RootType) (z : Signs) :
    forColumns γ xs z = forColumns γ ys z := by
  obtain ⟨hs, hd⟩ := dense_congr h γ 0
  rw [forColumns, forColumns, hs, hd]

/-- Use the collapse definition for a full dual partition of arbitrary parity. -/
def fullCount (dp : DualPart) (γ : RootType) (z : Signs) :=
  forColumns γ (bvFull dp γ) z

theorem fullCount_spec (dp : DualPart) (γ : RootType) (z : Signs) :
    fullCount dp γ z = Nat.card (Fibre γ (bvFull dp γ) z) :=
  forColumns_spec _ _ _

theorem fullCount_good (h : OrbitInput dp γ) (z : Signs) :
    fullCount dp γ z = count dp γ z :=
  forColumns_congr ((bvData_good h).full (bv_dimension_balance h)).2 γ z

/-- Checked count for ordinary marked diagrams, including mixed parity.
The quaternionic cases have different row and marking conditions. -/
def count? (dp : DualPart) (s : Kind) (z : Signs) : Option ℕ :=
  if quaternionic s then none
  else if DualOrbit dp (root s) ∧ Form dp s z then some (fullCount dp (root s) z)
  else none

theorem count?_spec {n : ℕ} :
    count? dp s z = some n ↔ quaternionic s = false ∧ DualOrbit dp (root s) ∧
      Form dp s z ∧ Nat.card (Fibre (root s) (bvFull dp (root s)) z) = n := by
  unfold count?
  split
  · next hq => simp [hq]
  · next hq =>
    split
    · next h => simp [h.1, h.2, fullCount_spec, Bool.eq_false_iff.mpr hq]
    · next h =>
      exact iff_of_false (by simp) (fun ha ↦ h ⟨ha.2.1, ha.2.2.1⟩)

theorem count?_zero_iff :
    count? dp s z = some 0 ↔ quaternionic s = false ∧ DualOrbit dp (root s) ∧
      Form dp s z ∧ Fibre (root s) (bvFull dp (root s)) z = ∅ := by
  rw [count?_spec, Nat.card_coe_set_eq, Set.ncard_eq_zero (fibre_finite _ _ _)]

/-- A nonempty marked fibre over the full dual has a valid real signature. -/
theorem full_form (h : DualOrbit dp (root s)) (hr : quaternionic s = false)
    (hn : (Fibre (root s) (bvFull dp (root s)) z).Nonempty) : Form dp s z := by
  obtain ⟨_, E, hv, hc, hs, _⟩ := hn
  have hz : SYD.sig E.unmark = z := by
    rw [SYD.unmark_sig] at hs
    simpa [SYD.intPair, Prod.ext_iff] using hs
  rw [← hz]
  constructor
  · rw [SYD.sig_total, hc, ← card_diagram (bvFull_sorted dp h.sorted _), h.bv_card]
  · have ht := (SYD.unmark_typed hv).signature
    rwa [Construction.root_ordinary hr] at ht

theorem count?_positive_iff (h : DualOrbit dp (root s)) (hr : quaternionic s = false) :
    (∃ n, count? dp s z = some n ∧ 0 < n) ↔ (Fibre (root s) (bvFull dp (root s)) z).Nonempty := by
  simp only [count?_spec, hr, h, true_and, and_assoc]
  have he := Set.ncard_pos (fibre_finite (root s) (bvFull dp (root s)) z)
  rw [← Nat.card_coe_set_eq] at he
  constructor
  · rintro ⟨_, _, rfl, hp⟩
    exact he.mp hp
  · intro hn
    exact ⟨_, full_form h hr hn, rfl, he.mpr hn⟩

theorem count?_good (h : OrbitInput dp (root s)) (hr : quaternionic s = false) {n : ℕ} :
    count? dp s z = some n ↔ Form dp s z ∧ Nat.card (DiagramFibre dp (root s) z) = n := by
  rw [count?_spec, and_iff_right hr, and_iff_right h.dualOrbit, ← fullCount_spec,
    fullCount_good h, count_spec]

/-- The coefficient identity holds even at ordered pairs outside the valid real forms. -/
theorem quasi_count (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) (z : Signs) :
    count dp (root s) z = Construction.twists dp s * Counting.count dp s z := by
  rw [count_spec, Construction.card_diagramFibre h hr hq, Counting.count_eq h.dualOrbit,
    Counting.good_only h]

/-- The marked and full-group programs agree, including rejection of invalid signatures. -/
theorem quasi_construction (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) (z : Signs) :
    count? dp s z = Construction.count? dp s z := by
  by_cases hz : Form dp s z
  · rw [Construction.count?_diagramFibre h hr hq hz]
    exact (count?_good h hr).mpr ⟨hz, rfl⟩
  · simp [count?, Construction.count?, hr, hz]

/-- Comparison with the connected count, for either branch in the counting interface. -/
theorem quasi_counting (h : OrbitInput dp (root s)) (hr : quaternionic s = false)
    (hq : Quasi dp (root s)) (z : Signs) (i : Branch) :
    count? dp s z = (Counting.count? dp s z i).map (Construction.twists dp s * ·) := by
  rw [quasi_construction h hr hq, Construction.count?_good h]

end BMSZ.MarkedCount
