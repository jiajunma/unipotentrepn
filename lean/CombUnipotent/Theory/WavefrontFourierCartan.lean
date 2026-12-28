import CombUnipotent.Theory.WavefrontFourierTraceZero

/-! # Nondegenerate Cartan pairing with the opposite nilradical -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

def cartanOnChart (C : ClassicalSpace V) : Module.End ℝ (Chart V) :=
  (chart.toLinearMap.comp (C.theta.comp chart.symm.toLinearMap)).restrictScalars ℝ

theorem cartan_chart (C : ClassicalSpace V) (T : Module.End ℂ V) :
    cartanOnChart C (chart T) = chart (C.theta T) := by
  change chart (C.theta (chart.symm (chart T))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem cartan_sq (C : ClassicalSpace V) (x : Chart V) :
    cartanOnChart C (cartanOnChart C x) = x := by
  obtain ⟨T,rfl⟩ := chart.surjective x
  rw [cartan_chart,cartan_chart,C.theta_sq]

theorem cartan_trace (C : ClassicalSpace V) (x y : Chart V) :
    tracePhase (cartanOnChart C x) y = tracePhase x (cartanOnChart C y) := by
  change (LinearMap.trace ℂ V
    (chart.symm (chart (C.theta (chart.symm x))) * chart.symm y)).re =
    (LinearMap.trace ℂ V (chart.symm x * chart.symm (chart (C.theta (chart.symm y))))).re
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← C.trace_theta
    (C.theta (chart.symm x) * chart.symm y),C.theta_mul,C.theta_sq]

theorem cartan_real {x : Chart V} (hx : x ∈ realLie C) :
    cartanOnChart C x ∈ realLie C := by
  change RealElement C (chart.symm (chart (C.theta (chart.symm x))))
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨C.theta_mem_g hx.skew,C.theta_real hx.real⟩

theorem cartan_negative {x : Chart V} (hx : x ∈ realLie C) (hn : x ≠ 0) :
    tracePhase (cartanOnChart C x) x < 0 := by
  have h := C.trace_cartan_neg hx.skew (by simpa using hn)
  rw [(C.sigma_eq_iff _).mpr hx.real] at h
  change (LinearMap.trace ℂ V (chart.symm (chart (C.theta (chart.symm x))) * chart.symm x)).re < 0
  rw [LinearEquiv.symm_apply_apply]
  exact h

theorem cartan_block {x : Chart V} (hx : x ∈ realBlocks hp) :
    cartanOnChart C x ∈ realBlocks hp := by
  have h := cartan_real (C := C) (x := x) hx.1
  refine ⟨h,diagonal_of_fixed hp h.skew ?_⟩
  change keepBlocks hp (chart.symm (chart (C.theta (chart.symm x)))) =
    chart.symm (chart (C.theta (chart.symm x)))
  rw [LinearEquiv.symm_apply_apply]
  have he : keepBlocks hp (C.theta (chart.symm x)) = C.theta (keepBlocks hp (chart.symm x)) := by
    simp only [diagonal_axes,map_add,C.theta_mul,theta_first,theta_middle,theta_last]
    abel
  obtain ⟨A,Y,hx'⟩ := hx.2
  rw [he,hx',keep_diagonal]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
