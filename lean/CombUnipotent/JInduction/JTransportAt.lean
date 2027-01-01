import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The coordinate formula at an output index. -/
theorem blockTransport_apply (e : C × H ≃ G) (A : Representation ℂ H U) (x : G × H) (B : C → Module.End ℂ U) (c : C) (v : U) : blockTransport e A x B c v = A (blockEntry e x.1⁻¹ c)⁻¹ (B (blockDest e x.1⁻¹ c) (A x.2⁻¹ v)) := by
  change biOperators A A ((blockEntry e x.1⁻¹ c)⁻¹, x.2)
      (B (blockDest e x.1⁻¹ c)) v = _
  rw [biOperators_apply]

end BMSZ.Counting.JInduction
