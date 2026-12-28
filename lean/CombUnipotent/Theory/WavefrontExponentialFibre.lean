import CombUnipotent.Theory.WavefrontVerticalCoordinates
import CombUnipotent.Theory.WavefrontVerticalHaar

/-! # Properness on the compact and nilpotent factors of an exponential fibre -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

def argument (x : Chart V) (z : C.compactGroup × realRadical C P) :=
  act x (productVariables C P z)

theorem argument_eq (x : Chart V) (z : C.compactGroup × realRadical C P) :
    argument x z = matrixMul (matrixMul (compactMatrix z.1) (x + z.2.val))
      (adjointMatrix C (compactMatrix z.1)) := by
  unfold argument
  rw [act_coordinates]
  change matrixMul (matrixMul (compactMatrix z.1) (x + chart (chart.symm z.2.val))) _ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem continuous_argument (x : Chart V) :
    Continuous (argument (C := C) (P := P) x) := by
  let h := (compact_embedding C).continuous.comp
    (continuous_fst (X := C.compactGroup) (Y := realRadical C P))
  have h₁ := matrixMul_continuous.comp
    (h.prodMk (continuous_const (y := x) |>.add (continuous_subtypeVal.comp continuous_snd)))
  have h₂ := (adjointMatrix C).continuous_of_finiteDimensional.comp h
  have h₃ := matrixMul_continuous.comp (h₁.prodMk h₂)
  change Continuous (fun z : C.compactGroup × realRadical C P ↦ argument x z)
  simpa only [Function.comp_def,Function.uncurry,Pi.add_apply,argument_eq] using h₃

variable {f : Chart V → ℂ}

theorem supported (x : Chart V) (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : C.compactGroup × realRadical C P ↦ f (argument x p)) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf.isCompact.isBounded
  obtain ⟨A,hA,h⟩ := vertical_proper C P x
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_closedBall (0 : realRadical C P) (A * (1+r))))
  intro z hz
  have hm := hr (subset_tsupport f (show argument x z ∈ Function.support f from hz))
  refine ⟨Set.mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have e : ‖argument x z‖ ≤ r := by simpa [Metric.mem_closedBall] using hm
  have g := h (productVariables C P z)
  change 1 + ‖chart (chart.symm z.2.val)‖ ≤ A * (1 + ‖argument x z‖) at g
  rw [LinearEquiv.apply_symm_apply] at g
  exact (le_add_of_nonneg_left zero_le_one).trans (g.trans (by gcongr))

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
