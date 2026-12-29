import CombUnipotent.Theory.JAMSNeutralCoordinates

/-! # Leading test diagonals and evaluation of the half-neutral functional -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

theorem leading_coordinates {f : Family} {n : ℕ} (d : Fin n → ℂ) :
    ∃ H : matrixDiagonal f n, ∀ i : Fin n, i.val < n / 2 → H.val.val i i = d i := by
  obtain ⟨H, hH⟩ := leadingExtension (f := f) d
  refine ⟨H, ?_⟩
  intro i hi
  exact (hH i).trans (leadingPart_rev d hi)

theorem neutralFunctional_probe {f : Family} {n : ℕ} (l : List ℤ) (i : Fin n) (hi : i.val < n / 2)
    (H : matrixDiagonal f n) (hH : ∀ j : Fin n, j.val < n / 2 → H.val.val j j = if j = i then 1
    else 0) :
    neutralFunctional f n l H = (l.getD i.val 0 : ℂ) / 2 := by
  rw [neutralFunctional_apply]
  rw [Finset.sum_eq_single i]
  · simp [hi, hH i hi]
  · intro j _ hji
    by_cases hj : j.val < n / 2
    · simp [hj, hH j hj, hji]
    · simp [hj]
  · intro h
    simp at h

theorem neutral_weight_split {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) (hl :
    l.length = n / 2) (H : matrixDiagonal f n) :
    weight l H.val = neutralFunctional f n l H - (2 : ℂ)⁻¹ * ∑ p ∈ classicalSlots f n,
      (H.val.val p.1 p.1 - H.val.val p.2 p.2) := by
  rw [neutralFunctional_apply l H]
  exact classical_weight_split hc l hl H.val

end BMSZ.Theory.Paper.JAMS.Family
