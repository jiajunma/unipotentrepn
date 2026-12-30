import CombUnipotent.LeviExtension.StableEvaluationKernel

/-! # The kernel containment follows by exhibiting lifted preimages -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U Z : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U] [AddCommGroup Z] [Module Ω Z]

/-- The kernel containment follows by exhibiting lifted preimages. -/
theorem laurent_extended_kernel {I : Type} (v : V →ₗ[Ω] U) (e : U →ₗ[Ω] Z) (P : Submodule Ω V) (hker_v : LinearMap.ker v ≤ P) (hv : Function.Surjective v) (A : I → End Ω U) (D : I → V → V) (hA : ∀ (P' : Submodule Ω U), LinearMap.ker e ≤ P' ↔ ∀ (i : I) (u : U), A i u ∈ P') (hD : ∀ (i : I) (x : V), v (D i x) = A i (v x)) (hDP : ∀ (i : I) (x : V), D i x ∈ P) : LinearMap.ker (e.comp v) ≤ P := by
  have hker_e : LinearMap.ker e ≤ Submodule.map v P := by
    apply (hA (Submodule.map v P)).mpr
    intro i u
    obtain ⟨x, hx⟩ := hv u
    refine Submodule.mem_map.mpr ⟨D i x, hDP i x, ?_⟩
    rw [hD i x, hx]
  exact stable_evaluation_kernel hker_e hker_v

end BMSZ.Theory.LeviExtension.Effective
