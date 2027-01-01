import CombUnipotent.JInduction.JTransportAt
import CombUnipotent.JInduction.JTransportInverse
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The coordinate formula in terms of a source index. -/
theorem blockTransport_source (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (x : G × H) (B : C → Module.End ℂ U) (c : C) (v : U) : blockTransport e A x B (blockDest e x.1 c) v = A (blockEntry e x.1 c) (B c (A x.2⁻¹ v)) := by
  obtain ⟨hdest, hentry⟩ := block_coordinate_inv φ e he x.1 c
  rw [blockTransport_apply, hentry, hdest, inv_inv]

end BMSZ.Counting.JInduction
