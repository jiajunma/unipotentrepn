import CombUnipotent.Cell.Stabilizer

/-! # Multiplicities of neutral eigenvalues without a choice of tableau -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open DualPart Orbit Diagonal

variable {xs : DualPart} {p : ℕ} {z : ℤ}

def freq {I : Type} [Fintype I] (x : I → ℤ) (z : ℤ) : ℕ :=
  ∑ i, if x i = z then 1 else 0

theorem freq_eq {I : Type} [Fintype I] (x : I → ℤ) (z : ℤ) :
    freq x z = Fintype.card {i // x i = z} := by
  rw [freq,sum_boole,Fintype.card_subtype]
  simp

theorem col_parity (hp : ∀ x ∈ xs, x%2 = p) (j : ℕ) (hj : 0 < xs.getD j 0) :
    xs.getD j 0 % 2 = p := by
  by_cases hi : j < xs.length
  · simpa [List.getD,hi] using hp xs[j] (List.getElem_mem hi)
  simp [List.getD,hi] at hj

abbrev Fibre (hs : xs.SortedGE) (z : ℤ) :=
  {d : ↥(diagram xs hs).cells // stringWeight d = z}

theorem in_column {hs : xs.SortedGE} (d : Fibre hs z) :
    z.natAbs < xs.getD d.val.val.2 0 ∧
      (xs.getD d.val.val.2 0 : ℤ) - 1 - 2*d.val.val.1 = z := by
  have hd := YoungDiagram.mem_iff_lt_colLen.mp d.val.prop
  have he := d.prop
  rw [stringWeight,column_diagram] at he
  rw [column_diagram] at hd
  change d.val.val.1 < xs.getD d.val.val.2 0 at hd
  change (xs.getD d.val.val.2 0 : ℤ) - 1 - 2*d.val.val.1 = z at he
  exact ⟨by omega,he⟩

/-- Each Jordan string containing z contributes it exactly once. -/
def stringsEquiv (hs : xs.SortedGE) (hp : ∀ x ∈ xs, x%2 = p) (hz : z%2 ≠ p) :
    Fibre hs z ≃ Fin (width xs z.natAbs) := by
  refine Equiv.ofBijective (fun d ↦ ⟨d.val.val.2,(width_iff hs _ _).mpr (in_column d).1⟩)
    ⟨?_,?_⟩
  · intro d e h
    have hj : d.val.val.2 = e.val.val.2 := congrArg Fin.val h
    have hd := (in_column d).2
    have he := (in_column e).2
    rw [hj] at hd
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) hj))
  · intro j
    have hj := (width_iff hs _ _).mp j.isLt
    have hc := col_parity hp j.val (by omega)
    let i : ℕ := ((xs.getD j.val 0 : ℤ) - 1 - z).toNat / 2
    have hi : i < xs.getD j.val 0 := by unfold i; omega
    have he : (xs.getD j.val 0 : ℤ) - 1 - 2*i = z := by unfold i; omega
    have hv : (i,j.val) ∈ (diagram xs hs).cells := by
      rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,column_diagram]
      exact hi
    refine ⟨⟨⟨(i,j.val),hv⟩,?_⟩,rfl⟩
    rw [stringWeight,column_diagram]
    exact he

theorem freq_strings (hs : xs.SortedGE) (hp : ∀ x ∈ xs, x%2 = p) (z : ℤ) :
    freq (stringWeight (μ := diagram xs hs)) z =
      if z%2 = p then 0 else width xs z.natAbs := by
  rw [freq_eq]
  split
  · next hz =>
    refine Fintype.card_eq_zero_iff.mpr ⟨fun d ↦ ?_⟩
    obtain ⟨hi,he⟩ := in_column (hs := hs) d
    have hc := col_parity hp d.val.val.2 (by omega)
    omega
  · next hz => exact (Fintype.card_congr (stringsEquiv hs hp hz)).trans (Fintype.card_fin _)

end

end BMSZ.Counting.Symbols
