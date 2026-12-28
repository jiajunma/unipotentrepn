import CombUnipotent.Theory.WavefrontFourierJoint
import CombUnipotent.Theory.WavefrontVerticalNear

/-! # Compact conjugation on ambient matrices -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

def compactConj (k : C.compactGroup) : Chart V ≃L[ℝ] Chart V :=
  ((chart.symm.trans (k.val.conj.trans chart)).restrictScalars ℝ).toContinuousLinearEquiv

theorem compactConj_act (v : Vertical C P) (x : Chart V) :
    compactConj v.k (x + chart v.R) = act x v := by
  change chart (v.k.val.conj (chart.symm (x + chart v.R))) = _
  rw [map_add,LinearEquiv.symm_apply_apply]
  rfl

theorem compactConj_matrix (k : C.compactGroup) (x : Chart V) :
    compactConj k x = matrixMul (matrixMul (compactMatrix k) x) (compactMatrix k⁻¹) := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  change chart (k.val.conj (chart.symm (chart X))) = _
  rw [LinearEquiv.symm_apply_apply,compactMatrix,compactMatrix,matrixMul_apply,matrixMul_apply]
  rfl

set_option maxHeartbeats 470000 in
theorem compactConj_continuous (C : ClassicalSpace V) :
    Continuous fun k : C.compactGroup ↦ (compactConj k).toContinuousLinearMap := by
  apply continuous_clm_apply.mpr
  intro x
  have hk := (compact_embedding C).continuous
  simp only [ContinuousLinearEquiv.coe_coe,compactConj_matrix]
  have hu := matrixMul_continuous.comp ((hk.prodMk (continuous_const (y := x))))
  have hv := matrixMul_continuous.comp (hu.prodMk (hk.comp continuous_inv))
  simpa only [Function.comp_def,Function.uncurry] using hv

theorem compactConj_prod (p : C.compactGroup × realRadical C P) (x : Chart V) :
    compactConj p.1 (x + p.2.val) = act x (productVariables C P p) := by
  have h := compactConj_act (assembleVertical p) x
  simpa only [assembleVertical,LinearEquiv.apply_symm_apply] using! h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
