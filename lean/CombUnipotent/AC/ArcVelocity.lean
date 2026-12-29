import Mathlib.Analysis.Calculus.Deriv.Shift
import CombUnipotent.AC.ArcVariation

/-! # Analytic coordinates of the logarithmic derivative -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

namespace Arc

variable (A : Arc Q)

theorem coefficient {a : ℂ} (ha : A.domain ∈ 𝓝 a) (v : V) (φ : Module.Dual ℂ V) :
    φ ((A.velocity a).val v) = ∑ j,
      deriv (fun z ↦ (finBasis ℂ V).coord j ((A.r z).val v)) a *
        φ (((A.r a)⁻¹).val (finBasis ℂ V j)) := by
  let e := finBasis ℂ V
  have ht := (A.tangent ha).1 v φ
  have he (z : ℂ) : φ ((A.localArc a z).val v) =
      ∑ j, e.coord j ((A.r (a+z)).val v) * φ (((A.r a)⁻¹).val (e j)) := by
    change φ (((A.r a)⁻¹).val ((A.r (a+z)).val v)) = _
    simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using
      (congrArg (fun u ↦ φ (((A.r a)⁻¹).val u)) (e.sum_repr ((A.r (a+z)).val v))).symm
  change HasDerivAt (fun z ↦ φ ((A.localArc a z).val v)) _ 0 at ht
  simp_rw [he] at ht
  apply ht.unique
  refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.mul_const ?_ _
  apply HasDerivAt.comp_const_add (f := fun z ↦ e.coord j ((A.r z).val v)) a 0
  rw [add_zero]
  exact ((A.forward v (e.coord j)).differentiable ha).hasDerivAt

theorem analytic_entry (v : V) (φ : Module.Dual ℂ V) :
    AnalyticAt ℂ (fun z ↦ φ ((A.velocity z).val v)) 0 := by
  let e := finBasis ℂ V
  have h : AnalyticAt ℂ (fun a ↦ ∑ j, deriv (fun z ↦ e.coord j ((A.r z).val v)) a *
      φ (((A.r a)⁻¹).val (e j))) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ ↦
      (analytic (A.forward v (e.coord j)) A.near).deriv.mul
        (analytic (A.backward (e j) φ) A.near)
  apply h.congr
  filter_upwards [eventually_eventually_nhds.mpr A.near] with a ha
  exact (A.coefficient ha v φ).symm

theorem analytic_coord (l : Module.Dual ℂ (matrixLie Q)) :
    AnalyticAt ℂ (fun z ↦ l (A.velocity z)) 0 := by
  obtain ⟨p,hp⟩ := Q.g.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Q.g.subtype_injective)
  let φ : Coordinate V := l.comp p
  let e := finBasis ℂ V
  let F (i) := φ.comp (LinearMap.smulRightₗ (e.coord i))
  have he (z) : l (A.velocity z) = ∑ j, F j ((A.velocity z).val (e j)) := by
    have h : φ (A.velocity z).val = l (A.velocity z) := congrArg l (DFunLike.congr_fun hp _)
    rw [← h]
    conv => lhs; rw [Cycle.expand (A.velocity z).val,map_sum]
    rfl
  simp_rw [he]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦ A.analytic_entry _ (F j)

end Arc

end BMSZ.AC.Isometry
