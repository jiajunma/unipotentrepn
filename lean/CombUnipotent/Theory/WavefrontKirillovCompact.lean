import CombUnipotent.Theory.WavefrontKirillovImage

/-! # Compact representatives of the real flag tangent directions -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def compactLift (C : ClassicalSpace V) (P : Submodule ℂ V) :
    realRadical C P →ₗ[ℝ] Chart V :=
  (realRadical C P).subtype + (cartanOnChart C).comp (realRadical C P).subtype

theorem compactLift_eq (z : realRadical C P) :
    compactLift C P z = z.val + cartanOnChart C z.val := rfl

theorem compactLift_real (z : realRadical C P) : compactLift C P z ∈ realLie C :=
  (realLie C).add_mem (radical_lie z.prop) (cartan_real (radical_lie z.prop))

theorem compactLift_compact (z : realRadical C P) :
    chart.symm (compactLift C P z) ∈ C.k := by
  apply C.mem_k.mpr
  refine ⟨(compactLift_real z).skew,?_⟩
  change C.theta (chart.symm (z.val + chart (C.theta (chart.symm z.val)))) =
    chart.symm (z.val + chart (C.theta (chart.symm z.val)))
  rw [map_add,LinearEquiv.symm_apply_apply,map_add,C.theta_sq,add_comm]

theorem compactLift_phase (z r : realRadical C P) :
    tracePhase (compactLift C P z) r.val = radicalPhase C P z r := by
  rw [compactLift_eq,map_add,LinearMap.add_apply,trace_zero_radical z.prop r.prop,zero_add]
  rfl

theorem compactLift_zero {z : realRadical C P} (hz : compactLift C P z ∈ parabolicLie C P) :
    z = 0 := by
  apply Subtype.ext
  by_contra hn
  have h := parabolic_zero hz z.prop
  rw [compactLift_phase] at h
  exact (cartan_negative (radical_lie z.prop) hn).ne h

theorem compact_tangent_zero
    (hker : ker (orbitDifferential X) ⊓ realLie C ≤ parabolicLie C P)
    {z : realRadical C P} (hz : orbitDifferential X (compactLift C P z) ∈ parabolicImage C P X) :
    z = 0 := by
  obtain ⟨a,ha,h⟩ := hz
  have h₁ : compactLift C P z - a ∈ ker (orbitDifferential X) := by
    rw [LinearMap.mem_ker,map_sub,h,sub_self]
  have h₂ := hker (show compactLift C P z - a ∈ _ from
    ⟨h₁,(realLie C).sub_mem (compactLift_real z) ha.1⟩)
  apply compactLift_zero
  simpa only [sub_add_cancel] using (parabolicLie C P).add_mem h₂ ha

end BMSZ.Theory.WavefrontRow.Incidence.Germs
