import CombUnipotent.Orbit.Eigenflag.StableLimit
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The count from actual pencils and the signed cycle coefficient -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

theorem stable_criterion (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) :
    stable_limit C T (cols E) k P ↔ admissible C T (cols E) k P ∧
      (exceptional (orthogonal s) k (cols E) = true → split_sign C T (position (cols E) k)) := by
  rw [stable_limit_iff hp.typed.partition hp.positive (permitted_second hp) hr.sign ht.1 hc,
    fixed_choice_iff hr hp ht hc]

/-- The point count uses the same sign test as (9.8), applied
only in the two exceptional rows. -/
theorem stable_count {D : ILS} (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D) :
    {P | stable_limit C T (cols E) k P}.ncard =
      if exceptional (orthogonal s) k (cols E) then
        (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0)
      else 1 := by
  simp only [stable_limit_iff hp.typed.partition hp.positive (permitted_second hp) hr.sign ht.1 hc]
  exact marked_count hr hp ht hc hf

/-- For each permitted term the coefficient counts pencils with a
stable special flag, counted once per flag. This comparison of
closed points precedes the local length calculation. -/
theorem stable_cycle_count {D : ILS} {c p : Signs} {m : SYD.Cycle}
    (hr : RowType C s 0) (hp : Permitted s k E) (ha : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c)) (hm : Over s (cols E) p m) :
    inductionMap s k m (point D.unmark) =
      m (point E) * ({P | stable_limit C T (cols E) k P}.ncard : ℤ) := by
  have hc := Infinitesimal.diagram_columns ht hn hf
  have hs : HasShape (term s k E c) (induceComplex s k (cols E)) := by
    rw [← (hp.term_spec ha).2.2]
    exact fun _ ↦ rfl
  have ht' := hc.change (Augmentation.same_shape he hs)
  simp only [stable_limit_iff hp.typed.partition hp.positive
    (permitted_second hp) hr.sign ht.1 ht']
  exact signed_cycle_count hr hp ha ht hn hf he hm

end BMSZ.Orbit.Eigenflag
