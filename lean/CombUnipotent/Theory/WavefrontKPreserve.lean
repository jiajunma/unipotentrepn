import CombUnipotent.Theory.WavefrontKAdjoint

/-! # Derivatives of curves in the flag stabilizer -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

theorem linear_derivative_mem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (S : Submodule ℝ F) (h : DifferentiableAt ℝ f x)
    (m : ∀ᶠ z in 𝓝 x, f z ∈ S) (v : E) : fderiv ℝ f x v ∈ S := by
  have : IsClosed (S : Set F) := S.isClosed_of_finiteDimensional
  let q := S.mkQ.toContinuousLinearMap
  have e : q ∘ f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [m] with t ht
    exact (Submodule.Quotient.mk_eq_zero S).mpr ht
  have d := congrArg (fun L : E →L[ℝ] (F ⧸ S) ↦ L v) e.fderiv_eq
  rw [fderiv_comp x q.differentiableAt h,q.fderiv,ContinuousLinearMap.comp_apply,
    fderiv_const_apply] at d
  exact (Submodule.Quotient.mk_eq_zero S).mp d

def preservingFlag (P : Submodule ℂ V) : Submodule ℝ (Chart V) where
  carrier := {x | ∀ v ∈ P, chart.symm x v ∈ P}
  zero_mem' := by simp
  add_mem' h g v hv := by
    rw [map_add,LinearMap.add_apply]
    exact P.add_mem (h v hv) (g v hv)
  smul_mem' a _ h v hv := by
    rw [← Complex.coe_smul,map_smul,LinearMap.smul_apply]
    exact P.smul_mem _ (h v hv)

theorem preservingFlag_compact {k : C.compactGroup} (e : k ∈ compactFix C P) :
    compactMatrix k ∈ preservingFlag P := by
  intro v hv
  rw [compactMatrix,LinearEquiv.symm_apply_apply]
  exact (e v).mpr hv

end BMSZ.Theory.WavefrontRow.Incidence.Germs
