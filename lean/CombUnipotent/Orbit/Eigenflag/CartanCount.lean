import CombUnipotent.Orbit.Eigenflag.Opposite

/-! # Fixed choices read from the signs in (9.8) -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

open scoped Classical

theorem multiplicity_eq (s : Kind) (k : ℕ) (E : SYD) :
    multiplicity s k (rows E) = if exceptional (orthogonal s) k (cols E) then 2 else 1 := by
  rw [SYD.multiplicity,exceptional,first_cols]
  cases orthogonal s <;> split <;> simp <;> split <;> omega

/-- Number of fixed choices. A split gap contributes two,
a nonsplit gap contributes none, and an ordinary flag contributes one. -/
theorem fixed_count (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) :
    {P | fixed_choice C T (cols E) k P}.ncard =
      if exceptional (orthogonal s) k (cols E) then
        (if split_sign C T (position (cols E) k) then 2 else 0)
      else 1 := by
  classical
  have h := top_flag_count hp.typed.partition hp.positive (permitted_second hp) hr.sign ht.1 hc
  have eq : {P | fixed_choice C T (cols E) k P} =
      {P | admissible C T (cols E) k P ∧
        (exceptional (orthogonal s) k (cols E) = true → split_sign C T (position (cols E) k))} :=
    Set.ext fun _ ↦ fixed_choice_iff hr hp ht hc
  rw [eq]
  cases he : exceptional (orthogonal s) k (cols E) <;> rw [he] at h
  · simpa using h
  · by_cases hs : split_sign C T (position (cols E) k)
    · simpa [hs] using h
    · simp [hs]

omit [FiniteDimensional ℂ V] in
/-- The primitive dimensions are those of (9.8) on the unmarked rows. -/
theorem split_sign_iff {D : ILS} (h : Fits C T D) (j : ℕ) :
    split_sign C T j ↔ value D.unmark j = eqPair 1 := by
  rw [Graded.fits_iff.mp h j]
  rfl

theorem marked_count {D : ILS} (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D) :
    {P | fixed_choice C T (cols E) k P}.ncard =
      if exceptional (orthogonal s) k (cols E) then
        (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0)
      else 1 := by
  classical
  rw [fixed_count hr hp ht hc]
  simp only [split_sign_iff hf]

end BMSZ.Orbit.Eigenflag
