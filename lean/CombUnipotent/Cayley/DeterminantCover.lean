import CombUnipotent.Cayley.LiftFaithful

/-! # The actual complex double cover by square roots in (4.7) and its admissible normalization -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

open PolarOrbit.Graded.Levi

/-- The linear group with vacuum equal to the indicated integral power. -/
def linear (C : ClassicalSpace V) (m : ℤ) : Cover C.complexK C where
  rep := C.complexK.subtype
  compact a := a.prop
  onto a ha := ⟨⟨a,ha⟩,rfl⟩
  vacuum := powerDet C 1 m

theorem linear_standard (C : ClassicalSpace V) (m : ℤ) : Standard (linear C m) 1 :=
  ⟨fun _ h _ ↦ Subtype.ext h,.inl fun _ ↦ rfl⟩

theorem linear_correction (C : ClassicalSpace V) (m : ℤ) : Correction (linear C m) 1 :=
  ⟨m,fun _ ↦ mul_one _⟩

def roots (C : ClassicalSpace V) : Subgroup (C.complexK × ℂˣ) :=
  MonoidHom.eqLocus (((Units.coeHom ℂ).comp (MonoidHom.snd _ _)) ^ 2)
    ((powerDet C 1 1).comp (MonoidHom.fst _ _))

theorem in_roots (a : C.complexK) (z : ℂˣ) :
    (a,z) ∈ roots C ↔ z.val^2 = gradeDet C a.val 1 := by
  change z.val^2 = gradeDet C a.val 1 ^ (1:ℤ) ↔ _
  rw [zpow_one]

def first (C : ClassicalSpace V) : roots C →* C.complexK :=
  (MonoidHom.fst _ _).comp (roots C).subtype

def half (C : ClassicalSpace V) : roots C →* ℂ :=
  (Units.coeHom ℂ).comp ((MonoidHom.snd _ _).comp (roots C).subtype)

theorem onto (C : ClassicalSpace V) : Function.Surjective (first C) := by
  intro a
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (gradeDet C a.val 1) (show 0 < 2 by decide)
  have h : z ≠ 0 := by
    intro he
    exact (grade_stable a 1).ne (hz.symm.trans (by rw [he,zero_pow (by decide)]))
  exact ⟨⟨(a,Units.mk0 z h),(in_roots _ _).mpr hz⟩,rfl⟩

def double (C : ClassicalSpace V) (m : ℤ) : Cover (roots C) C where
  rep := C.complexK.subtype.comp (first C)
  compact a := (first C a).prop
  onto a ha := by
    obtain ⟨g,hg⟩ := onto C ⟨a,ha⟩
    exact ⟨g,congrArg Subtype.val hg⟩
  vacuum := ((powerDet C 1 m).comp (first C)) *
    (Units.coeHom ℂ).comp (half C).toHomUnits⁻¹

def deck (C : ClassicalSpace V) : roots C :=
  ⟨(1,-1),(in_roots _ _).mpr (by
    rw [Units.val_neg,Units.val_one,gradeDet,detOn_id (fun _ _ ↦ rfl)];norm_num)⟩

theorem genuine (C : ClassicalSpace V) :
    first C (deck C) = 1 ∧ half C (deck C) = -1 := ⟨rfl,rfl⟩

theorem double_standard (C : ClassicalSpace V) (m : ℤ) : Standard (double C m) (half C) := by
  refine ⟨fun i h hη ↦ Subtype.ext (Prod.ext (Subtype.ext h) (Units.ext hη)),.inr
    ⟨fun i ↦ (in_roots _ _).mp i.prop,deck C,rfl,rfl⟩⟩

theorem double_correction (C : ClassicalSpace V) (m : ℤ) : Correction (double C m) (half C) := by
  refine ⟨m,fun i ↦ ?_⟩
  change (gradeDet C (first C i).val 1 ^ m * (i.val.2⁻¹ : ℂˣ).val) * i.val.2.val = _
  rw [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
  rfl

end Lift

end Levi

end BMSZ.Cayley
