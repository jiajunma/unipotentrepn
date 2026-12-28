import CombUnipotent.Theory.WavefrontFrameDirections

/-! # Differential criteria for a single-group Liouville density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {ι : Type}

variable [Fintype ι] [DecidableEq ι]

def ParamDensity (C : ClassicalSpace V) (b : Basis ι ℝ E) (f : E → Chart V) (x : E) (w : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ finrank ℝ (orbitTangent C (chart.symm (f x))) = Fintype.card ι ∧
    ∃ v : ι → orbitTangent C (chart.symm (f x)),
      (∀ i, fderiv ℝ f x (b i) = (v i).val) ∧ w = frameDensity v

theorem paramDensity_mk {b : Basis ι ℝ E} {f : E → Chart V} {w : ℝ} (hx : chart.symm (f x) = X)
    (hf : DifferentiableAt ℝ f x) (hd : finrank ℝ (orbitTangent C X) = Fintype.card ι)
    (v : ι → orbitTangent C X) (hv : ∀ i, fderiv ℝ f x (b i) = (v i).val)
    (hw : w = frameDensity v) : ParamDensity C b f x w := by
  subst X
  exact ⟨hf,hd,v,hv,hw⟩

theorem ParamDensity.nonneg {b : Basis ι ℝ E} {f : E → Chart V} {w : ℝ}
    (h : ParamDensity C b f x w) : 0 ≤ w := by
  obtain ⟨_,_,v,_,rfl⟩ := h
  exact frameDensity_nonneg v

end BMSZ.Theory.WavefrontRow.Incidence.Germs
