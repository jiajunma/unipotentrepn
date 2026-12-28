import CombUnipotent.Theory.WavefrontGermFourier

/-! # The real strictly triangular subspace and its additive Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def realRadical (C : ClassicalSpace V) (P : Submodule ℂ V) : Submodule ℝ (Chart V) where
  carrier := {x | chart.symm x ∈ Levi.strict C P ∧ C.IsReal (chart.symm x)}
  zero_mem' := by simp [IsReal]
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    constructor
    · rw [map_add]
      exact (Levi.strict C P).add_mem ha hb
    intro x
    simp only [map_add,LinearMap.add_apply,ha' x,hb' x]
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    constructor
    · rw [← Complex.coe_smul,map_smul]
      exact (Levi.strict C P).smul_mem _ hx
    intro v
    simp only [← Complex.coe_smul,map_smul,LinearMap.smul_apply,map_smulₛₗ,Complex.conj_ofReal,hx' v]

def radicalDimension (C : ClassicalSpace V) (P : Submodule ℂ V) : ℕ :=
  finrank ℝ (realRadical C P)

theorem radial_integrable (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure] :
    Integrable (fun x : realRadical C P ↦ ((1 + ‖x‖) ^ (radicalDimension C P + 1))⁻¹) dR := by
  have h : (finrank ℝ (realRadical C P) : ℝ) < ((radicalDimension C P + 1 : ℕ) : ℝ) :=
    by simp [radicalDimension]
  refine (integrable_one_add_norm (μ := dR) h).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.rpow_neg (show 0 ≤ 1 + ‖x‖ by positivity),Real.rpow_natCast]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
