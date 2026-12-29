import CombUnipotent.AC.CayleyParameters
import CombUnipotent.AC.RatioCoordinates
import CombUnipotent.Analysis.IntegralPolarNumerator

/-! # Polynomial test bound for all components of the compact complex group -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

open OrbitFibre.Regular Reflect

variable [FiniteDimensional ℂ V]

def parameter (Q : ClassicalSpace V) : (Fin (finrank ℂ Q.k) → ℂ) →ₗ[ℂ] Module.End ℂ V :=
  Q.k.subtype.comp (finBasis ℂ Q.k).equivFun.symm.toLinearMap

def chartRelation (t : Q.complexK) (y : Module.End ℂ V)
    (z : Fin (finrank ℂ Q.k) → ℂ) : Prop :=
  LinearMap.det (1 - parameter Q z) ≠ 0 ∧
  (1 - parameter Q z) * y = (1 + parameter Q z) * t.val.toLinearMap

theorem chart_point {t : Q.complexK} {y : Module.End ℂ V} (hy : y ∈ chart t) :
    ∃ z, chartRelation t y z := by
  obtain ⟨u,hu⟩ := chart_parameters hy
  refine ⟨(finBasis ℂ Q.k).equivFun u,?_⟩
  have he : parameter Q ((finBasis ℂ Q.k).equivFun u) = u.val :=
    congrArg Subtype.val ((finBasis ℂ Q.k).equivFun.symm_apply_apply u)
  unfold chartRelation
  rwa [he]

theorem solve {A B y : Module.End ℂ V} (h : LinearMap.det A ≠ 0) (he : A * y = B) :
    adj A * B = LinearMap.det A • y := by
  have hh : A * (adj A * B) = A * (LinearMap.det A • y) := by
    rw [← mul_assoc,mul_adj,smul_mul_assoc,one_mul,mul_smul_comm,he]
  exact LinearMap.ext fun v ↦ (CayleyArc.unit.mp h).injective (LinearMap.congr_fun hh v)

theorem chart_linear (t : Q.complexK) (l : Dual ℂ (Module.End ℂ V)) :
    Ratio (chartRelation t) l := by
  have hr := Expression.linear (parameter Q)
  have ha := (Expression.constant 1).sub hr
  have hb := ((Expression.constant 1).add hr).comp (Expression.constant t.val.toLinearMap)
  obtain ⟨p,hp⟩ := (ha.adjugate.comp hb).profile l
  obtain ⟨q,hq⟩ := ha.det
  refine ⟨p,q,fun y z hz ↦ ?_⟩
  rw [hq,hp]
  refine ⟨hz.1,?_⟩
  exact (congrArg l (solve hz.1 hz.2)).trans ((map_smul l _ _).trans (smul_eq_mul _ _))

/-- Issue 211. There is no assumption about connected components. -/
theorem group_bound (Q : ClassicalSpace V) : GroupBound Q := by
  intro n f hf h
  obtain ⟨t,ht⟩ := dominant_chart h
  exact rational_bound (fun _ hy ↦ chart_point (t := t) hy) ht
    (fun i ↦ Ratio.polynomial (chart_linear t) (hf i))

end BMSZ.AC.Boundary
