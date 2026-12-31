import CombUnipotent.LeviExtension.PencilFibreIdentity
import CombUnipotent.LeviExtension.PencilWittEntry

/-! # Cancel the common sum from both sides -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {l : ℕ} (w d : Fin l → ℕ) (n : ℕ)

/-- Cancel the common sum from both sides. -/
theorem pencil_fibre_restrict (b : ℕ)
    (hb : b + (∑ i : Fin l, if n + 1 < w i then d i else 0) =
      (∑ i : Fin l, if n < w i then d i else 0)) :
    b = (∑ i : Fin l, if w i = n + 1 then d i else 0) := by
  exact Nat.add_right_cancel (hb.trans (pencil_fibre_identity w d n))

end BMSZ.Theory.LeviExtension.Effective
