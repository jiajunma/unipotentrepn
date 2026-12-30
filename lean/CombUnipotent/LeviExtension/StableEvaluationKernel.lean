import CombUnipotent.LeviExtension.FibreKernelLe

/-! # A kernel of a composite lies in P under the two kernel hypotheses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]
variable {M Z : Type} [AddCommGroup M] [Module Ω M] [AddCommGroup Z] [Module Ω Z]

/-- A kernel of a composite lies in P under the two kernel hypotheses. -/
theorem stable_evaluation_kernel {v : M →ₗ[Ω] U} {e : U →ₗ[Ω] Z} {P : Submodule Ω M} (hker_e : LinearMap.ker e ≤ Submodule.map v P) (hker_v : LinearMap.ker v ≤ P) : LinearMap.ker (e.comp v) ≤ P := by
  intro x hx
  have hx' : (e.comp v) x = 0 := LinearMap.mem_ker.mp hx
  have hvx : v x ∈ LinearMap.ker e := by
    apply LinearMap.mem_ker.mpr
    simpa using hx'
  rcases Submodule.mem_map.mp (hker_e hvx) with ⟨p, hp, hvp⟩
  have hxp : x - p ∈ LinearMap.ker v := by
    rw [LinearMap.mem_ker, map_sub, hvp, sub_self]
  have hmem := P.add_mem (hker_v hxp) hp
  simpa using hmem

end BMSZ.Theory.LeviExtension.Effective
