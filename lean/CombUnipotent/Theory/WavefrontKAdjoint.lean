import CombUnipotent.Theory.WavefrontKPatch
import CombUnipotent.Theory.WavefrontStabilizerHaar

/-! # Conjugation by the compact stabilizer preserves the flag quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

omit [FiniteDimensional ℂ V] in
theorem commute_S (k : C.compactGroup) (v : V) :
    C.S (k.val v) = k.val (C.S v) := by
  rw [C.S_apply,C.S_apply,k.prop.2 v,map_smul]

theorem compactConj_lift (k : compactFix C P) (r : realRadical C P) :
    compactConj k.val (compactLift C P r) = compactLift C P (radicalConj k r) := by
  rw [compactLift_eq,compactLift_eq,map_add,radicalConj_val]
  congr 1
  change chart (k.val.val.conj (chart.symm (chart (C.theta (chart.symm r.val))))) =
    chart (C.theta (chart.symm (chart (k.val.val.conj (chart.symm r.val)))))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  apply congrArg chart
  ext v
  change k.val.val (C.S (chart.symm r.val (C.S (k.val.val.symm v)))) =
    C.S (k.val.val (chart.symm r.val (k.val.val.symm (C.S v))))
  have h : C.S (k.val.val.symm v) = k.val.val.symm (C.S v) := commute_S k.val⁻¹ _
  rw [h,commute_S]

theorem compactConj_parabolic (k : compactFix C P) {x : Chart V} (hx : x ∈ parabolicLie C P) :
    compactConj k.val x ∈ parabolicLie C P := by
  refine ⟨compactConj_real k.val ⟨x,hx.1⟩,?_⟩
  intro v hv
  change chart.symm (chart _) v ∈ P
  rw [LinearEquiv.symm_apply_apply]
  have h : k.val.val.symm ∈ fixSpace P := (fixSpace P).inv_mem k.prop
  exact (k.prop _).mpr (hx.2 _ ((h v).mpr hv))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
