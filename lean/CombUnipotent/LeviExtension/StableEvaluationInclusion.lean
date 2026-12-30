import CombUnipotent.LeviExtension.FibreKernelLe
import CombUnipotent.LeviExtension.StableEvaluationKernel

/-! # The range and intertwining hypotheses supply the first lemma's hypotheses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]
variable {M Z : Type} [AddCommGroup M] [Module Ω M] [AddCommGroup Z] [Module Ω Z]

/-- The range and intertwining hypotheses supply the first lemma's hypotheses. -/
theorem stable_evaluation_inclusion
    {I : Type} {v : M →ₗ[Ω] U} {e : U →ₗ[Ω] Z} {P : Submodule Ω M}
    {A : I → End Ω U} {D : I → M → M}
    (hker_v : LinearMap.ker v ≤ P) (hv_surj : Function.Surjective v)
    (hrange : LinearMap.ker e = ⨆ i : I, LinearMap.range (A i))
    (hD_mem : ∀ (i : I) (x : M), D i x ∈ P)
    (hD_intertwine : ∀ (i : I) (x : M), v (D i x) = A i (v x)) :
    LinearMap.ker (e.comp v) ≤ P := by
  have hQ : ∀ i : I, LinearMap.range (A i) ≤ Submodule.map v P := by
    intro i u hu
    rcases hu with ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hv_surj x
    refine ⟨D i y, hD_mem i y, ?_⟩
    rw [hD_intertwine i y, hy, hx]
  have hker_e : LinearMap.ker e ≤ Submodule.map v P := by
    rw [hrange]
    exact iSup_le hQ
  exact stable_evaluation_kernel hker_e hker_v

end BMSZ.Theory.LeviExtension.Effective
