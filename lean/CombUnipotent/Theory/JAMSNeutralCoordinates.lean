import CombUnipotent.Theory.JAMSNeutralFunctional

/-! # Reading and extending the leading diagonal entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

theorem leadingExtension {f : Family} {n : ℕ} (d : Fin n → ℂ) :
    ∃ H : matrixDiagonal f n, ∀ i : Fin n, H.val.val i i = leadingPart d i - leadingPart d i.rev
      := by
  let e : Fin n → ℂ := fun i ↦ leadingPart d i - leadingPart d i.rev
  have he : ∀ i : Fin n, e i.rev = -e i := by
    intro i
    simp only [e, Fin.rev_rev, neg_sub]
  let x : f.Lie n := ⟨Matrix.diagonal e, diagonal_skew_of_rev he⟩
  refine ⟨⟨x, Matrix.isDiag_diagonal e⟩, ?_⟩
  intro i
  change Matrix.diagonal e i i = e i
  simp

theorem half_entries_injective {n : ℕ} {l k : List ℤ} (hl : l.length = n / 2) (hk : k.length = n /
    2) (h : ∀ i : Fin n, i.val < n / 2 → (l.getD i.val 0 : ℂ) / 2 = (k.getD i.val 0 : ℂ) / 2) :
    l = k := by
  apply List.ext_getElem (hl.trans hk.symm)
  intro i hi hj
  have hin : i < n / 2 := by omega
  have hin' : i < n := by omega
  have he := h ⟨i, hin'⟩ hin
  rw [List.getD_eq_getElem l 0 hi, List.getD_eq_getElem k 0 hj] at he
  have he' : (l[i] : ℂ) = (k[i] : ℂ) := by
    linear_combination (2 : ℂ) * he
  exact_mod_cast he'

end BMSZ.Theory.Paper.JAMS.Family
