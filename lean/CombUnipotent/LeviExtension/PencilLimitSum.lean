import CombUnipotent.LeviExtension.PencilLimitSource
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The pencil-limit value cancels the subtracted component -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- The pencil-limit value cancels the subtracted component. -/
theorem pencil_limit_sum (z : Change) (hz : z.r ≤ hd Y) : value (z.apply Y) 2 + z.r = value Y 0 := by
  rw [(pencil_limit_source (Y := Y) z).2, value_zero Y]
  apply Prod.ext
  · change (hd Y).1 - z.r.1 + z.r.1 = (hd Y).1
    exact Nat.sub_add_cancel hz.1
  · change (hd Y).2 - z.r.2 + z.r.2 = (hd Y).2
    exact Nat.sub_add_cancel hz.2

end BMSZ.Theory.LeviExtension.Effective
