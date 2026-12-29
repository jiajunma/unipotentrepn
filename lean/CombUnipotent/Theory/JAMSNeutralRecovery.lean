import CombUnipotent.Theory.JAMSNeutralEvaluation

/-! # Recovery of the entire doubled parameter from its functional -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

theorem neutralFunctional_injective {f : Family} {n : ℕ} {l k : List ℤ} (hl : l.length = n / 2) (hk
    : k.length = n / 2) (h : neutralFunctional f n l = neutralFunctional f n k) :
    l = k := by
  apply half_entries_injective hl hk
  intro i hi
  let d : Fin n → ℂ := fun j => if j = i then 1 else 0
  obtain ⟨H, hH⟩ := leading_coordinates (f := f) (n := n) d
  have hH' : ∀ j : Fin n, j.val < n / 2 →
      H.val.val j j = if j = i then 1 else 0 := by
    intro j hj
    simpa [d] using hH j hj
  have heq : neutralFunctional f n l H = neutralFunctional f n k H := by
    rw [h]
  rw [neutralFunctional_probe l i hi H hH',
    neutralFunctional_probe k i hi H hH'] at heq
  exact heq

end BMSZ.Theory.Paper.JAMS.Family
