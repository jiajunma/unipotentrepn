import CombUnipotent.Theory.JAMSLiftPath
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Theory.JAMSZeroDirection
import CombUnipotent.Theory.JAMSCompact

/-! # Unitarity with zero differential in both unitary rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift UniversalEnvelopingAlgebra PolarPath

/-- Normalize the matrix without altering the phase. Compact averaging
then takes place on the given space, including in the genuine row. -/
theorem unitary_zero_lie {cv : Bool} {z : Signs} {xs : DualPart}
    {X : Action (Unitary cv z)} (h : SpecialUnitary cv z xs X)
    {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d)
    (hz : ∀ x : Family.linear.Lie (z.1 + z.2), d (ι ℂ x) = 0) :
    Unitarizable X := by
  let g : UnitaryFock.GroupLabel := (cv, z)
  letI : CompactSpace ↥(compactPart g) := compact_part_compact g
  refine specialA_compact_image h.1 (includeCompact g) (include_continuous g) ?_
  intro x
  obtain ⟨c, k, hc, he, _⟩ := compact_representative
    (UnitaryFock.Opposition.metric g) (Family.signature_metric_square g)
    (fun _ ↦ ⟨Family.metric_of_unitary, Family.unitary_of_metric⟩) x
  refine ⟨k, ?_⟩
  rw [← he, map_mul, specialA_zero_on_direction h.1 hd hz c hc, mul_one]

end BMSZ.Theory.Paper.JAMS
