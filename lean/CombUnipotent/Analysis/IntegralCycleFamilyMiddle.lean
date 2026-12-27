import CombUnipotent.Analysis.IntegralCycleFamilyFlag

/-! # Identifying the middle summand in the two induction arguments -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open BMSZ.Orbit.SYD Isotropic

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {A U R : ClassicalGroup} {F : ClassicalGroup.Family A U R s xs q}
  {k : Cases s xs} (u : F.Coordinates k)

theorem middle_coordinate (x : A.V) :
    u.frame.native.j (u.C₀.e x) = u.C₂.e (u.split.j x) :=
  u.split.middleReal_apply u.C₀ u.C₂ u.first.metric u.second.metric x

theorem middle_cartan (x : A.V) :
    U.space.L (u.split.j x) = u.split.j (A.space.L x) := by
  apply u.C₂.e.injective
  rw [← u.C₂.rotate_apply,← middle_coordinate u,u.frame.native.middle,
    u.C₀.rotate_apply,middle_coordinate]

theorem perpendicular (z : U.V) (hz : z ∈ u.split.flag) (x : A.V) :
    U.space.B (U.space.L z) (u.split.j x) = 0 := by
  obtain ⟨y,rfl⟩ := A.space.J_surjective x
  rw [← u.split.real]
  exact u.split.orth _ hz _

theorem lands (x : A.V) : u.split.j x ∈ middle U.space u.split.flag := by
  intro z hz
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,LinearMap.add_apply,perpendicular u _ hb,add_zero]
  rw [← U.space.B_L, middle_cartan]
  exact perpendicular u _ ha _

theorem middle_injective : Function.Injective u.split.j := by
  intro x y h
  apply u.C₀.e.injective
  apply u.frame.native.j.injective
  rw [middle_coordinate,middle_coordinate,h]

theorem middle_rank : finrank ℂ A.V = finrank ℂ (middle U.space u.split.flag) := by
  have h := (flag u).dimension
  rw [A.rank]
  rw [u.split.rank,U.rank,u.size] at h
  omega

/-- The middle summand of the open orbit is exactly the middle quotient
used in parabolic induction of nilpotent orbits. -/
def middle_equiv : A.V ≃ₗ[ℂ] middle U.space u.split.flag :=
  LinearEquiv.ofInjectiveOfFinrankEq (u.split.j.codRestrict _ (lands u))
    (fun _ _ h ↦ middle_injective u (congrArg Subtype.val h)) (middle_rank u)

theorem middle_form (x y : A.V) :
    (flag u).adapted.space.B (middle_equiv u x) (middle_equiv u y) = A.space.B x y :=
  u.split.form x y

theorem middle_real (x : A.V) :
    (flag u).adapted.space.J (middle_equiv u x) = middle_equiv u (A.space.J x) :=
  Subtype.ext (u.split.real x)

theorem middle_grading (x : A.V) :
    (flag u).adapted.space.L (middle_equiv u x) = middle_equiv u (A.space.L x) :=
  Subtype.ext (middle_cartan u x)

theorem middle_action (g : A.G) (x : A.V) :
    (U.native.defining.data.rep (u.frame.embedding g)).val (u.split.j x) =
      u.split.j ((A.native.defining.data.rep g).val x) := by
  apply u.C₂.e.injective
  have h := u.frame.native.action g (u.C₀.e x)
  rw [middle_coordinate] at h
  exact (u.C₂.action _ _).symm.trans (h.trans ((congrArg u.frame.native.j
    (u.C₀.action g x)).trans (middle_coordinate u _)))

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
