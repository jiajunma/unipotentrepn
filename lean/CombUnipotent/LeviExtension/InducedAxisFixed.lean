import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The conjugated real matrix is real. -/
theorem levi_action_real (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hC : ∀ a b, C (a * b) = C a * C b) (d r : Matrix κ κ ℂ) (hd : C d = d) (hr : C r = r) (x : Matrix κ κ ℂ) (hx : C x = x) : C (leviSandwich d r x) = leviSandwich d r x := by
  calc
    C (leviSandwich d r x) = C (d * x * r) := by rw [levi_action_apply]
    _ = C (d * x) * C r := hC (d * x) r
    _ = (C d * C x) * C r := by rw [hC d x]
    _ = d * x * r := by rw [hd, hx, hr]
    _ = leviSandwich d r x := (levi_action_apply d r x).symm

end BMSZ.Theory.LeviExtension
