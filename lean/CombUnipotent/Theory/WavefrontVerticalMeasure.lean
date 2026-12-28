import CombUnipotent.Theory.WavefrontVerticalVariables

/-! # The product measure in the orbital descent variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem act_coordinates (x : Chart V) (v : Vertical C P) :
    act x v = matrixMul (matrixMul (compactMatrix v.k) (x + chart v.R))
      (adjointMatrix C (compactMatrix v.k)) := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  rw [act,LinearEquiv.symm_apply_apply,← compactMatrix_inv,← map_add,compactMatrix,
    compactMatrix,matrixMul_apply,matrixMul_apply]
  rfl

theorem measurable_act (x : Chart V) :
    Measurable fun v : Vertical C P ↦ act x v := by
  simp only [act_coordinates]
  have h := measurable_vertical (C := C) (P := P)
  have h₁ := matrixMul_continuous.measurable.comp
    (h.fst.prodMk ((measurable_const (a := x)).add h.snd))
  have h₂ := (adjointMatrix C).continuous_of_finiteDimensional.measurable.comp h.fst
  have hm := matrixMul_continuous.measurable.comp (h₁.prodMk h₂)
  simpa only [Function.comp_def,Function.uncurry,Pi.add_apply] using hm

def verticalMeasure (dk : Measure C.compactGroup) (dR : Measure (realRadical C P)) :
    Measure (Vertical C P) :=
  (dk.prod dR).map (productVariables C P)

variable (dk : Measure C.compactGroup) [IsFiniteMeasure dk]
    (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure]

instance : SFinite (verticalMeasure dk dR) := by unfold verticalMeasure; infer_instance

theorem vertical_decay :
    Integrable (weight (radicalDimension C P + 1)) (verticalMeasure dk dR) := by
  rw [verticalMeasure,integrable_map_equiv]
  change Integrable (fun p : C.compactGroup × realRadical C P ↦
    ((1 + ‖chart (chart.symm p.2.val)‖) ^ (radicalDimension C P + 1))⁻¹) _
  simp only [LinearEquiv.apply_symm_apply]
  exact (radial_integrable dR).comp_snd dk

omit [IsFiniteMeasure dk] in
theorem vertical_scale {t : ℝ} (ht : 0 < t) (f : Vertical C P → ℂ) :
    (∫ v, f (dilate t⁻¹ v) ∂verticalMeasure dk dR) =
      (t : ℂ)^(radicalDimension C P) * ∫ v, f v ∂verticalMeasure dk dR := by
  simp only [verticalMeasure,integral_map_equiv,dilate_product]
  exact product_scale dk dR ht (f ∘ productVariables C P)

theorem vertical_haar : Haar (verticalMeasure dk dR) (radicalDimension C P) :=
  ⟨measurable_act,⟨_,vertical_decay dk dR⟩,vertical_proper C P,fun _ ht ↦ vertical_scale dk dR ht⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
