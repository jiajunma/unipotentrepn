import CombUnipotent.Annihilator.IntegralStabilizer
import CombUnipotent.Annihilator.Central

/-! # Freeness at regular complex weights and the full root geometry theorem
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A generic real multiple of a regular weight meets no integral wall. -/
theorem avoid_mirrors (z : B.Weight) (hz : R.RegularWeight z) :
    ∃ t : ℝ, ∀ a : R.positive × ℤ, R.wallForm a ((t : ℂ) • z) ≠ 0 := by
  let f (a : R.positive × ℤ) := ((a.2 : ℂ) / z (R.coroot a.1.val)).re
  have h : ∃ t : ℝ, t ∉ Set.range f := by
    by_contra! h
    exact Set.not_countable_univ ((Set.countable_range f).mono (fun t _ ↦ h t))
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun a ha ↦ ht ⟨a, ?_⟩⟩
  rw [wallForm, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at ha
  have he := (div_eq_iff (hz _ a.1.prop)).mpr ha.symm
  exact (congrArg Complex.re he).trans (Complex.ofReal_re t)

theorem regular_fixed (z : B.Weight) (hz : R.RegularWeight z)
    (w : R.weyl) (hw : w.val z = z) : w = 1 := by
  obtain ⟨t, ht⟩ := R.avoid_mirrors z hz
  let y := (t : ℂ) • z
  obtain ⟨S, ha, hy, he⟩ := R.incident_system y
  have hp (a) : 0 < S.val a y := (hy a).lt_of_ne fun h ↦ ht a ((he a).mp h.symm)
  have hm : w.val.toEquiv ∈ S.group := by
    rw [WallSystem.group, ha]
    exact R.linear_mem w
  have hf : w.val.toEquiv y = y := by
    change w.val ((t : ℂ) • z) = _
    rw [map_smul, hw]
  have hg := S.regular_free hp hm hf
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact DFunLike.congr_fun hg x

theorem regular_action (z : B.Weight) (hz : R.RegularWeight z) :
    Function.Injective (fun w : R.weyl ↦ w.val z) := by
  intro u v h
  apply inv_mul_eq_one.mp
  apply R.regular_fixed z hz
  change u.val.symm (v.val z) = z
  exact (congrArg u.val.symm h.symm).trans (u.val.symm_apply_apply z)

/-- All five root geometry statements, for the given Cartan in the Borel. -/
theorem root_geometry : RootGeometry R :=
  ⟨R.finite_weyl, R.regular_action, R.positive_sum_regular, R.regular_dominant_shift,
    R.integral_of_root_difference⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
