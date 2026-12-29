import CombUnipotent.Orbit.Eigenflag.CartanCount

/-! # Counting fixed choices on the signed induction table -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

/-- Each term in the signed table has a split pair at an
exceptional length. This includes the odd deficit in (9.37). -/
theorem exceptional_term (hp : Permitted s k E)
    (ho : exceptional (orthogonal s) k (cols E) = true) (c : Signs) :
    value (term s k E c) (position (cols E) k) = eqPair 1 := by
  have hn : ¬ quaternionic s := fun h ↦ Bool.false_ne_true ((quaternionic_ordinary hp h).symm.trans ho)
  have hs : oddFree s = orthogonal s := by
    cases s <;> simp_all only [quaternionic,oddFree,orthogonal,not_true_eq_false]
  rw [top_position hp.typed.partition.sorted hp.positive (permitted_second hp),first_cols]
  rw [exceptional,first_cols] at ho
  by_cases h : rows E ≤ k
  · simp [h] at ho
    simp [term,changeRows,Change.apply,h,hs,ho.1,ho.2]
  · simp [h] at ho
    simp [term,changeRows,Change.apply,h,hs,ho.1,ho.2]

/-- On a target with the indicated signed diagram, the number of
fixed choices is the coefficient in the signed induction table. -/
theorem term_count {D : ILS} {c : Signs} (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D)
    (he : value D.unmark = value (term s k E c)) :
    {P | fixed_choice C T (cols E) k P}.ncard = SYD.multiplicity s k (rows E) := by
  rw [marked_count hr hp ht hc hf,multiplicity_eq,he]
  split
  · rename_i ho
    simp [exceptional_term hp ho]
  · rfl

end BMSZ.Orbit.Eigenflag
