import CombUnipotent.JInduction.JTransportPair
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Translating an arbitrary point of a coset. -/
theorem block_coordinate_product (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) (c : C) (w : H) :
    g * e (c,w) = e (blockDest e g c, blockEntry e g c * w) := by
  rw [he c w, ← mul_assoc, block_coordinate e g c, coset_product φ e he]

end BMSZ.Counting.JInduction
