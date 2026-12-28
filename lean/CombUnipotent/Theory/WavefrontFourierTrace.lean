import CombUnipotent.Theory.WavefrontGermFourier
import CombUnipotent.Classical.Trace

/-! # Nondegeneracy of the trace phase on each real classical Lie algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def realLie (C : ClassicalSpace V) : Submodule ℝ (Chart V) where
  carrier := {x | RealElement C (chart.symm x)}
  zero_mem' := by
    change RealElement C (chart.symm 0)
    rw [map_zero]
    exact ⟨C.g.zero_mem,fun x ↦ by simp⟩
  add_mem' := by
    intro a b ha hb
    change RealElement C (chart.symm (a+b))
    rw [map_add]
    exact ⟨C.g.add_mem ha.skew hb.skew,fun x ↦ by
      simp only [LinearMap.add_apply,map_add,ha.real x,hb.real x]⟩
  smul_mem' := by
    intro a x hx
    change RealElement C (chart.symm (a • x))
    rw [← Complex.coe_smul,map_smul]
    exact ⟨C.g.smul_mem _ hx.skew,fun v ↦ by
      simp only [LinearMap.smul_apply,map_smulₛₗ,Complex.conj_ofReal,hx.real v]⟩

def tracePhase : Chart V →ₗ[ℝ] Chart V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ pairing
  (fun _ _ _ ↦ by simp only [pairing,map_add,add_mul,Complex.add_re])
  (fun _ _ _ ↦ by simp only [pairing,← Complex.coe_smul,map_smul,smul_mul_assoc,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])
  (fun _ _ _ ↦ by simp only [pairing,map_add,mul_add,Complex.add_re])
  (fun _ _ _ ↦ by simp only [pairing,← Complex.coe_smul,map_smul,mul_smul_comm,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])

theorem tracePhase_right (C : ClassicalSpace V) :
    ∀ y ∈ realLie C, (∀ x ∈ realLie C, tracePhase x y = 0) → y = 0 := by
  intro y hy h
  change RealElement C (chart.symm y) at hy
  by_contra hn
  have hne : chart.symm y ≠ 0 := by simpa using hn
  have hx : chart (C.theta (chart.symm y)) ∈ realLie C := by
    change RealElement C (chart.symm (chart _))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨C.theta_mem_g hy.skew,C.theta_real hy.real⟩
  have hneg := C.trace_cartan_neg hy.skew hne
  rw [(C.sigma_eq_iff _).mpr hy.real] at hneg
  have he := h _ hx
  change (LinearMap.trace ℂ V
    (chart.symm (chart (C.theta (chart.symm y))) * chart.symm y)).re = 0 at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact hneg.ne he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
