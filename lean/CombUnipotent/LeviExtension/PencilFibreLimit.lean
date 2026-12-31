import CombUnipotent.LeviExtension.PencilFibreTrace
import CombUnipotent.LeviExtension.PencilFibreSingular
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # The fibre width sum decomposes by row length and a singular indicator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool)

/-- The fibre width sum decomposes by row length and a singular indicator. -/
theorem pencil_fibre_limit (h : δ = true → 0 < l) : (∑ i : Fin l, pencilColumnWidth δ i.val (d i)) = (∑ i : Fin l, if 1 < i.val+1 then d i else 0) + (if δ then 1 else 0) := by
  calc
    (∑ i : Fin l, pencilColumnWidth δ i.val (d i)) =
        ∑ i : Fin l, ((if 1 < i.val + 1 then d i else 0) +
          (if i.val = 0 ∧ δ = true then (1 : ℕ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact pencil_fibre_trace d δ i
    _ = (∑ i : Fin l, if 1 < i.val + 1 then d i else 0) + (if δ then 1 else 0) := by
      rw [Finset.sum_add_distrib, pencil_fibre_singular (δ := δ) h]

end BMSZ.Theory.LeviExtension.Effective
