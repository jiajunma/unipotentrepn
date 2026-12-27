import CombUnipotent.Cayley.LiftCover

/-! # Retraction from the preimage of the nilpotent stabilizer to the preimage of the triple centralizer -/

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

abbrev point (p : Cover G C) (t : Normal C) := (Central t).comap p.rep

abbrev triple (p : Cover G C) (t : Normal C) := (group t).comap p.rep

def forget (p : Cover G C) (t : Normal C) : point p t →* Central t :=
  p.rep.subgroupComap (Central t)

def restrict (p : Cover G C) (t : Normal C) : triple p t →* group t :=
  p.rep.subgroupComap (group t)

def embed (p : Cover G C) (t : Normal C) : triple p t →* point p t :=
  Subgroup.inclusion fun _ h ↦ lies (t := t) ⟨_,h⟩

omit [FiniteDimensional ℂ V] in
theorem forget_surjective (p : Cover G C) (t : Normal C) :
    Function.Surjective (forget p t) := by
  intro a
  obtain ⟨g,hg⟩ := p.onto _ a.prop.1
  exact ⟨⟨g,show p.rep g ∈ Central t by rw [hg];exact a.prop⟩,Subtype.ext hg⟩

variable (H : Standard p η)

include H in
theorem prescribed (x : point p t) :
    ∃ y : triple p t, restrict p t y = projection t (forget p t x) ∧ η y.val = η x.val := by
  let a := projection t (forget p t x)
  obtain ⟨j,⟨hj,hη⟩,_⟩ := above H (member a).1 x.val (projected_det (forget p t x))
  exact ⟨⟨j,show p.rep j ∈ group t by rw [hj];exact a.prop⟩,Subtype.ext hj,hη⟩

omit [FiniteDimensional ℂ V] in
include H in
theorem pair_ext {x y : triple p t} (h : restrict p t x = restrict p t y)
    (hη : η x.val = η y.val) : x = y :=
  Subtype.ext (H.ext (congrArg Subtype.val h) hη)

def project (H : Standard p η) (t : Normal C) : point p t →* triple p t where
  toFun x := (prescribed H x).choose
  map_one' := pair_ext H (by rw [(prescribed H _).choose_spec.1,map_one,map_one,map_one])
    (prescribed H _).choose_spec.2
  map_mul' x y := pair_ext H (by
    rw [(prescribed H _).choose_spec.1,map_mul,map_mul,map_mul,(prescribed H x).choose_spec.1,
      (prescribed H y).choose_spec.1]) (by
    rw [(prescribed H _).choose_spec.2,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,
      (prescribed H x).choose_spec.2,(prescribed H y).choose_spec.2])

theorem square (x : point p t) :
    restrict p t (project H t x) = projection t (forget p t x) :=
  (prescribed H x).choose_spec.1

theorem preserving (x : point p t) : η (project H t x).val = η x.val :=
  (prescribed H x).choose_spec.2

theorem split (x : triple p t) : project H t (embed p t x) = x :=
  pair_ext H ((square H _).trans (retract (restrict p t x))) (preserving H _)

end Lift

end Levi

end BMSZ.Cayley
