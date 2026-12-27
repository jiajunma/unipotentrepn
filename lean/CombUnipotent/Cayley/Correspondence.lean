import CombUnipotent.Cayley.Surjections

/-! # Kostant–Sekiguchi as a bijection of actual conjugacy classes in (9.5) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

variable (hs : RowType C s 0)

/-- The map of JAMS p. 60. The inverse likewise uses any compatible
homomorphism with prescribed real orbit. -/
def correspondence (hs : RowType C s 0) : orbits C ≃ imaginaryOrbits C where
  toFun O := real ((graded_onto hs O).choose)
  invFun R := graded ((real_onto hs R).choose)
  left_inv O := ((same _ _).mpr (real_onto hs _).choose_spec).trans (graded_onto hs O).choose_spec
  right_inv R := ((same _ _).mp (graded_onto hs _).choose_spec).trans (real_onto hs R).choose_spec

theorem on_triple (t : Normal C) : correspondence hs (graded t) = real t :=
  (same _ t).mp (graded_onto hs _).choose_spec

attribute [local instance 100] LieRing.ofAssociativeRing

theorem on_hom (O : orbits C) {ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} (h : Compatible C ρ)
    (hx : ρ Sl.X ∈ O.val) :
    (correspondence hs O).val = orbit C.realGroup (ρ Sl.e) := by
  have ho : O = graded h.triple := by
    obtain ⟨u,rfl⟩ := graded_onto hs O
    apply graded_eq.mpr
    rw [← h.triple.map_X,h.recover]
    exact hx
  have he := h.triple.map_e
  rw [h.recover] at he
  rw [ho,on_triple,he]
  rfl

theorem graph (O : orbits C) (R : imaginaryOrbits C) :
    correspondence hs O = R ↔
      ∃ ρ, Compatible C ρ ∧ ρ Sl.X ∈ O.val ∧ ρ Sl.e ∈ R.val := by
  constructor
  · rintro rfl
    obtain ⟨ρ,h,hx⟩ := exists_hom hs O
    exact ⟨ρ,h,hx,by rw [on_hom hs O h hx]; exact mem _ _⟩
  · rintro ⟨ρ,h,hx,he⟩
    obtain ⟨t,rfl⟩ := real_onto hs R
    apply Subtype.ext
    rw [on_hom hs O h hx]
    exact (equal.mpr he).symm

end KS

end BMSZ.Cayley
