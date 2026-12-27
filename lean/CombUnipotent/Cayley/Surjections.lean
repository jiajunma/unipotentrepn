import CombUnipotent.Cayley.Orbits

/-! # Every orbit on either side is obtained from a compatible homomorphism -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

def graded (t : Normal C) : orbits C :=
  ⟨Mode.graded.orbit C t.X,t.X,t.minus,t.nilpotent,rfl⟩

def real (t : Normal C) : imaginaryOrbits C :=
  ⟨orbit C.realGroup (imaginary t.E),t.E,t.e,t.raising,rfl⟩

theorem graded_eq {t u : Normal C} : graded t = graded u ↔ u.X ∈ Mode.graded.orbit C t.X :=
  Subtype.ext_iff.trans (equal (G := C.complexK))

theorem real_eq {t u : Normal C} :
    real t = real u ↔ ∃ f ∈ C.realGroup, ∀ x, u.E (f x) = f (t.E x) :=
  (Subtype.ext_iff.trans equal).trans imaginary_iff

theorem same (t u : Normal C) : graded t = graded u ↔ real t = real u :=
  graded_eq.trans (Normal.orbit_iff.trans real_eq.symm)

theorem graded_onto (hs : RowType C s 0) : Function.Surjective (graded (C := C)) := by
  intro O
  obtain ⟨E,h,hz,he⟩ := (classification hs O).prop
  obtain ⟨t,_,_,hr⟩ := realize hs h hz
  refine ⟨t,Subtype.ext ?_⟩
  change Mode.graded.orbit C t.X = _
  rw [← locus_eq C t.minus hr,he]
  exact congrArg Subtype.val ((classification hs).symm_apply_apply O)

theorem real_onto (hs : RowType C s 0) : Function.Surjective (real (C := C)) := by
  rintro ⟨_,T,h,⟨l,hl⟩,rfl⟩
  obtain ⟨t,ht,he,_⟩ := realize hs (h.read_typed hs l) (h.read_signature hl)
  refine ⟨t,Subtype.ext (equal.mpr (imaginary_iff.mpr ?_))⟩
  exact (real_orbit_iff t.e h ht hl).mpr (congrArg point he)

end KS

end BMSZ.Cayley
