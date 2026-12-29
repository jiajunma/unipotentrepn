import CombUnipotent.Theory.JAMSQuadraticShift
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # The quadratic equation on every type A action in (2.2) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Quadratic

/-- The infinitesimal character fixes the Casimir scalar even when the
parameter is singular or the space is infinite dimensional. -/
theorem quadratic_scalar {n : ℕ} {l : List ℤ} (hl : l.length = n)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed l d) (v : V) :
    d (casimir n) v = scalar n l • v := by
  obtain ⟨I, hI, hk⟩ := hd
  refine ideal_scalar_action I.asIdeal d _ _ (fun u hu ↦ hk u
    (TwoSidedIdeal.mem_asIdeal.mp hu)) ?_ v
  exact TwoSidedIdeal.mem_asIdeal.mpr (hI.1.2.1 (scalar_kernel hl))

end BMSZ.Theory.Paper.JAMS
