import CombUnipotent.Cayley.LiftProjection

/-! # The unipotent kernel lifts isomorphically and is maximal in the faithful representation -/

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

variable (H : Standard p η)

abbrev radical (H : Standard p η) (t : Normal C) := (project H t).ker

theorem mem_radical (x : point p t) :
    x ∈ radical H t ↔ forget p t x ∈ kernel t ∧ η x.val = 1 := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← square H,← preserving H]
  exact ⟨fun h ↦ by rw [h,map_one,Subgroup.coe_one,map_one];exact ⟨rfl,rfl⟩,
    fun h ↦ pair_ext H (h.1.trans (map_one _).symm)
      (h.2.trans (map_one _).symm)⟩

def descend (H : Standard p η) (t : Normal C) : radical H t →* kernel t :=
  ((forget p t).comp (radical H t).subtype).codRestrict (kernel t)
    (fun x ↦ ((mem_radical H x.val).mp x.prop).1)

theorem descend_bijective (H : Standard p η) (t : Normal C) :
    Function.Bijective (descend H t) := by
  constructor
  · intro x y h
    have hx := ((mem_radical H x.val).mp x.prop).2
    have hy := ((mem_radical H y.val).mp y.prop).2
    exact Subtype.ext (Subtype.ext (H.ext
      (congrArg (fun z : kernel t ↦ z.val.val) h) (hx.trans hy.symm)))
  · intro y
    obtain ⟨x,hx⟩ := forget_surjective p t y.val
    let z := x * (embed p t (project H t x))⁻¹
    have hz : z ∈ radical H t := by
      unfold z
      rw [MonoidHom.mem_ker,map_mul,map_inv,split,mul_inv_cancel]
    have he : forget p t (embed p t (project H t x)) = 1 := by
      change sectionMap t (restrict p t (project H t x)) = _
      rw [square,hx,MonoidHom.mem_ker.mp y.prop,map_one]
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change forget p t z = y.val
    unfold z
    rw [map_mul,map_inv,he,hx,inv_one,mul_one]

def equivalence (H : Standard p η) (t : Normal C) : radical H t ≃* kernel t :=
  MulEquiv.ofBijective _ (descend_bijective H t)

def UnipotentSubgroup (p : Cover G C) (η : G →* ℂ) (U : Subgroup (point p t)) : Prop :=
  ∀ x ∈ U, IsNilpotent ((p.rep x.val).toLinearMap - 1) ∧ η x.val = 1

theorem greatest (H : Standard p η) (t : Normal C) :
    IsGreatest {U : Subgroup (point p t) | U.Normal ∧ UnipotentSubgroup p η U}
      (radical H t) := by
  constructor
  · refine ⟨inferInstance,fun x hx ↦ ?_⟩
    obtain ⟨hh,hη⟩ := (mem_radical H x).mp hx
    exact ⟨unipotent hh,hη⟩
  · rintro U ⟨hn,hU⟩
    have := hn.map _ (forget_surjective p t)
    have hu : AllUnipotent (U.map (forget p t)) := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hU _ hx).1
    exact fun x hx ↦ (mem_radical H x).mpr ⟨maximal hu ⟨_,hx,rfl⟩,(hU x hx).2⟩

end Lift

end Levi

end BMSZ.Cayley
