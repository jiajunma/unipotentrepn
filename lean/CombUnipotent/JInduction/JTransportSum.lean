import CombUnipotent.JInduction.JTransportPerm
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Reindex the sum of output vectors by the source coset. -/
theorem block_dest_sum [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (g : G) (f : C → Z) :
    (∑ c : C, f (blockDest e g c)) = ∑ c : C, f c := by
  exact (Equiv.ofBijective (blockDest e g)
    (block_dest_bijective φ e he g)).sum_comp f

end BMSZ.Counting.JInduction
