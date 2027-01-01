import CombUnipotent.JInduction.JTransportAtSource
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Two transports at the composite output index. -/
theorem blockTransport_comp_apply (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (x : G × H) (y : G × H) (B : C → Module.End ℂ U) (c : C) (v : U) :
  blockTransport e A x (blockTransport e A y B) (blockDest e x.1 (blockDest e y.1 c)) v = A (blockEntry e x.1 (blockDest e y.1 c) * blockEntry e y.1 c) (B c (A (x.2 * y.2)⁻¹ v)) := by
  rw [blockTransport_source φ e he A x (blockTransport e A y B)
      (blockDest e y.1 c) v,
    blockTransport_source φ e he A y B c (A x.2⁻¹ v), mul_inv_rev]
  change (A (blockEntry e x.1 (blockDest e y.1 c)) *
      A (blockEntry e y.1 c))
      (B c ((A y.2⁻¹ * A x.2⁻¹) v)) =
    A (blockEntry e x.1 (blockDest e y.1 c) * blockEntry e y.1 c)
      (B c (A (y.2⁻¹ * x.2⁻¹) v))
  rw [← map_mul A (blockEntry e x.1 (blockDest e y.1 c))
      (blockEntry e y.1 c),
    ← map_mul A y.2⁻¹ x.2⁻¹]

end BMSZ.Counting.JInduction
