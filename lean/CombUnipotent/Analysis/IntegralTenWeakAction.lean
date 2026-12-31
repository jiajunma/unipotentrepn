import CombUnipotent.Analysis.IntegralTenCharacter
import CombUnipotent.Analysis.OpenCellClosureOperator

/-! # Weak continuity of the entire enveloping action from scalar derivatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}

open Filter OpenCell.Closure
variable [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [BaireSpace X]

theorem scalar_limit (T : ℕ → X →L[ℂ] ℂ) (L : X →ₗ[ℂ] ℂ)
    (ht : ∀ x, Tendsto (fun n ↦ T n x) atTop (𝓝 (L x))) : Continuous L := by
  let q := fun n ↦ (normSeminorm ℂ ℂ).comp (T n).toLinearMap
  have hb : BddAbove (Set.range q) := by
    rw [Seminorm.bddAbove_range_iff]
    exact fun x ↦ (ht x).norm.bddAbove_range
  have hc : Continuous (⨆ n, q n : Seminorm ℂ X) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup q (fun n ↦ (T n).continuous.norm) hb
  have hu : Continuous ((normSeminorm ℂ ℂ).comp L) := by
    apply Seminorm.continuous_of_le hc
    intro x
    exact le_of_tendsto (ht x).norm (Eventually.of_forall fun n ↦ (le_ciSup hb n) x)
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  exact hu.tendsto' _ _ (by rw [map_zero])

theorem Derived.weak (h : Derived t d) (r : R) (L : X →L[ℂ] ℂ) :
    Continuous fun x ↦ L (d r x) := by
  unfold Derived at h
  have hr := SetLike.ext_iff.mp h r |>.mpr (by trivial)
  revert L
  refine Algebra.adjoin_induction
    (motive := fun r _ ↦ ∀ L : X →L[ℂ] ℂ, Continuous fun x ↦ L (d r x)) ?_ ?_ ?_ ?_ hr
  · rintro r ⟨a,ha⟩ L
    let T := fun n ↦ (step n : ℂ)⁻¹ • (L.comp (t (a (step n))) - L.comp (t (a 0)))
    refine scalar_limit T (L.toLinearMap.comp (d r)) fun x ↦ ?_
    have ht : Tendsto step atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
    change Tendsto (fun n ↦ (step n : ℂ)⁻¹ • (L (t (a (step n)) x) - L (t (a 0) x)))
      atTop (𝓝 (L (d r x)))
    simpa only [Function.comp_def,zero_add,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
      using (ha x L).tendsto_slope_zero.comp ht
  · intro c L
    rw [AlgHom.commutes]
    exact L.continuous.comp (continuous_const.smul continuous_id)
  · intro a b _ _ ha hb L
    simp only [map_add,LinearMap.add_apply]
    exact (ha L).add (hb L)
  · intro a b _ _ ha hb L
    rw [map_mul]
    exact hb ⟨L.toLinearMap.comp (d a),ha L⟩

end InductionStep

end BMSZ.Analysis.SectionTen
