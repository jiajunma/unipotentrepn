import CombUnipotent.Orbit.Eigenflag.TermCount
import CombUnipotent.Analysis.IntegralMarkTraceShape
import CombUnipotent.Orbit.Marked931
import CombUnipotent.Orbit.RealClasses

/-! # Fixed choices for actual nilpotent matrices over each permitted term -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

/-- The matrix shape in the fixed-point calculation follows
from (9.8) and the columns of a permitted term. Trailing zero
rows and the choice of a marking do not affect this argument. -/
theorem signed_term_count {D : ILS} {c : Signs} (hr : RowType C s 0) (hp : Permitted s k E)
    (ha : c ∈ choices s k E) (ht : T ∈ C.p) (hn : IsNilpotent T)
    (hf : Fits C T D) (he : point D.unmark = point (term s k E c)) :
    {P | fixed_choice C T (cols E) k P}.ncard = SYD.multiplicity s k (rows E) := by
  have hc := Infinitesimal.diagram_columns ht hn hf
  have hm := (hp.term_spec ha).2.2
  have hs : HasShape (term s k E c) (induceComplex s k (cols E)) := by
    rw [← hm]
    exact fun _ ↦ rfl
  exact term_count hr hp ht (hc.change (Augmentation.same_shape he hs)) hf
    (c := c) (congrArg Subtype.val he)

/-- Compare the flag count directly with the combinatorial cycle
coefficient, for any cycle over the fixed inducing shape.
The geometric assertion that each fixed choice contributes one
copy of the source length requires a separate specialization argument. -/
theorem signed_cycle_count {D : ILS} {c p : Signs} {m : SYD.Cycle}
    (hr : RowType C s 0) (hp : Permitted s k E) (ha : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c)) (hm : Over s (cols E) p m) :
    inductionMap s k m (point D.unmark) =
      m (point E) * ({P | fixed_choice C T (cols E) k P}.ncard : ℤ) := by
  rw [he,hm.coefficient hp ha,signed_term_count hr hp ha ht hn hf he]

end BMSZ.Orbit.Eigenflag
