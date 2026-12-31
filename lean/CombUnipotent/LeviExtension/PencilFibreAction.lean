import CombUnipotent.LeviExtension.PencilFibreResidual
import CombUnipotent.LeviExtension.PencilFibreCenter
import CombUnipotent.LeviExtension.PencilColumnLength
import CombUnipotent.LeviExtension.PencilColumnWidth
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # Isolate the short-row contribution and sum the pointwise identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (n : ℕ)

/-- Isolate the short-row contribution and sum the pointwise identity. -/
theorem pencil_fibre_action {l : ℕ} (d : Fin l → ℕ) (δ : Bool) (n : ℕ) :
    (∑ i : Fin l, if pencilColumnLength δ i.val = n+1 then d i else 0) =
      (∑ i : Fin l, if i.val+1 = (n+2)+1 then d i else 0) +
        (if n = 0 ∧ δ = false then (∑ i : Fin l, if i.val+1 = 0+1 then d i else 0) else 0) := by
  calc
    (∑ i : Fin l, if pencilColumnLength δ i.val = n + 1 then d i else 0) =
        ∑ i : Fin l, ((if i.val + 1 = (n + 2) + 1 then d i else 0) +
          (if n = 0 ∧ δ = false then (if i.val + 1 = 0 + 1 then d i else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact pencil_fibre_residual (d := d) (δ := δ) (n := n) i
    _ = (∑ i : Fin l, if i.val + 1 = (n + 2) + 1 then d i else 0) +
        (∑ i : Fin l, if n = 0 ∧ δ = false then (if i.val + 1 = 0 + 1 then d i else 0) else 0) := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [pencil_fibre_center d δ n]

end BMSZ.Theory.LeviExtension.Effective
