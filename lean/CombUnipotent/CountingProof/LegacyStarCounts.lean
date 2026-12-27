import CombUnipotent.CountingProof.LegacyStarPolynomial
import CombUnipotent.CountingProof.QuaternionicPaperInput
import CombUnipotent.MYD.FixedFormCount

/-! # Legacy CS and DS versus cell counts and the checked real-form counts -/

namespace BMSZ.Counting.LegacyStar
open DualPart Orbit Quaternionic Pieri

variable {xs : DualPart} {z : Signs}

theorem cs_cells (h : OrbitInput xs .C) (z : Signs) :
    coefficient xs z =
      some (Nat.card {t : AllPaperC xs // cellSignC t.2 = z} : ℤ) := by
  rw [Nat.card_congr (selectedCAt h z),countC_eq h,coefficient_eq h]

/-- Returning the zero polynomial is a successful calculation. This is
exactly the obstruction from the quasi-distinguished shape test. -/
theorem cs_zero_iff (h : OrbitInput xs .C) :
    polynomial xs = some 0 ↔ ¬ DualPart.Quasi xs .C := by
  constructor
  · intro he hq
    have hc := evaluation h
    rw [he,Option.map_some,map_zero,Option.some.injEq] at hc
    have hp : 0 < rowProduct xs := by
      rw [← card_ExtC h,Nat.card_pos_iff]
      exact ⟨(nonempty_C h).1.mpr hq,inferInstance⟩
    omega
  · intro hn
    have hz (z : Signs) : countC xs z = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦ hn ((countC_positive_iff h z).mp hp).1
    rw [polynomial,countCS_eq h]
    simp [hz]

theorem cs_checked (h : OrbitInput xs .C) (hz : Form xs .Cstar z) (i : Branch) :
    coefficient xs z = (count? xs .Cstar z i).map Nat.cast := by
  have ho : DualOrbit xs (root .Cstar) := h.dualOrbit
  rw [coefficient_eq h,count?,ite_eq_left ⟨ho,hz⟩,count_eq ho,good_only (s := .Cstar) h]
  simp [goodCount,decorations,specialCount,quaternionic]

/-- After both DS assertions have passed, the CS call has the right
parity exactly when there really is a first row to delete. -/
theorem ds_inner_check (h : checks xs 0 = true) :
    checks xs.tail 1 = true ↔ xs ≠ [] := by
  rw [checks_iff] at h ⊢
  cases xs with
  | nil => simp
  | cons x xs =>
    have hl := h.2
    rw [List.length_cons] at hl
    exact iff_of_true ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem x hr),
      by rw [List.tail_cons]; omega⟩ (List.cons_ne_nil _ _)

theorem ds_cells (h : OrbitInput xs .D) :
    countDS xs = if xs = [] then none else some (Nat.card (AllPaperD xs)) := by
  rw [Nat.card_congr (selectedD h),card_ExtD h,countDS_eq h]

/-- An unbalanced ordered signature has zero multiplicity. -/
def dsAt (xs : DualPart) (z : Signs) : Option ℕ :=
  (countDS xs).map fun n ↦ if z = (xs.sum/2,xs.sum/2) then n else 0

theorem ds_ordered (h : OrbitInput xs .D) (z : Signs) :
    dsAt xs z = if xs = [] then none else some (countD xs z) := by
  rw [dsAt,countDS_eq h,countD_product h]
  split_ifs <;> rfl

theorem ds_cells_at (h : OrbitInput xs .D) (z : Signs) :
    dsAt xs z = if xs = [] then none else
      some (Nat.card {t : AllPaperD xs // cellSignD t.2 = z}) := by
  rw [Nat.card_congr (selectedDAt h z),countD_eq h,ds_ordered h]

theorem ds_support (h : OrbitInput xs .D) (z : Signs) :
    (∃ c : ℕ, dsAt xs z = some c ∧ 0 < c) ↔
      xs ≠ [] ∧ DualPart.Quasi xs .D ∧ z = (xs.sum/2,xs.sum/2) := by
  rw [ds_ordered h,← countD_positive_iff h]
  by_cases he : xs = []
  · simp [he]
  · rw [ite_eq_right he,and_iff_right he]
    simp

theorem ds_zero_iff (h : OrbitInput xs .D) :
    countDS xs = some 0 ↔ ¬ DualPart.Quasi xs .D := by
  have hp : 0 < rowProduct xs.tail ↔ DualPart.Quasi xs .D := by
    rw [← card_ExtD h,Nat.card_pos_iff, and_iff_left (inferInstance : Finite (ExtD xs))]
    exact (nonempty_D h).1
  rw [countDS_eq h,← hp]
  split
  · next he => rw [he]; simp [rowProduct]
  · simp

theorem ds_checked (h : OrbitInput xs .D) (hz : Form xs .Dstar z) (i : Branch) :
    countDS xs = if xs = [] then none else count? xs .Dstar z i := by
  have ho : DualOrbit xs (root .Dstar) := h.dualOrbit
  have hz₁ : z.1 = z.2 := hz.allowed
  have hz₂ : z.1 + z.2 = xs.sum := hz.dimension
  have he : z = (xs.sum/2,xs.sum/2) := Prod.ext (by simp; omega) (by simp; omega)
  have hv : DualOrbit xs (root .Dstar) ∧ Form xs .Dstar z := ⟨ho,hz⟩
  rw [countDS_eq h,count?,ite_eq_left hv,count_eq ho,good_only (s := .Dstar) h]
  simp [goodCount,decorations,specialCount,quaternionic,countD_product h,he]

theorem ds_discrepancy_iff (h : OrbitInput xs .D) (hz : Form xs .Dstar z) (i : Branch) :
    countDS xs ≠ count? xs .Dstar z i ↔ xs = [] := by
  have ho : DualOrbit xs (root .Dstar) := h.dualOrbit
  have hv : DualOrbit xs (root .Dstar) ∧ Form xs .Dstar z := ⟨ho,hz⟩
  rw [ds_checked h hz i,count?,ite_eq_left hv]
  split <;> simp_all

/-- Apply the mathematical descent of Counting §10.3, including its
empty-orbit clause, to express the expected DS result using CS. -/
theorem ds_descent (h : OrbitInput xs .D) :
    countCS (1 : ℕ) 1 (orbitDescent xs .D) = some (Nat.card (AllPaperD xs)) := by
  rw [countCS_one (xs := orbitDescent xs .D) h.descent,Nat.card_congr (selectedD h),
    card_ExtD h]
  cases xs <;> rfl

theorem ds_failure_value (h : OrbitInput xs .D) (hf : countDS xs = none) :
    xs = [] ∧ checks xs 0 = true ∧ checks xs.tail 1 = false ∧
    Nat.card (AllPaperD xs) = 1 ∧ countD xs (0,0) = 1 := by
  have he := ((countDS_none_iff h.sorted).mp hf).resolve_left (not_not.mpr h)
  have hc := (checks_D h.sorted).mpr h
  rw [Nat.card_congr (selectedD h),card_ExtD h,countD_product h]
  exact ⟨he,hc,Bool.eq_false_iff.mpr (fun hp ↦ (ds_inner_check hc).mp hp he),
    by rw [he]; rfl,by rw [he]; rfl⟩

end BMSZ.Counting.LegacyStar
