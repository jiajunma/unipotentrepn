import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # A kernel presented by ranges lies in every subspace containing the operator values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- A kernel presented by ranges lies in every subspace containing the operator values. -/
theorem fibre_kernel_le (e : M →ₗ[Ω] Z) (A : I → End Ω M) (P : Submodule Ω M)
    (hk : LinearMap.ker e = ⨆ i, LinearMap.range (A i)) :
    LinearMap.ker e ≤ P ↔ ∀ (i : I) (x : M), A i x ∈ P := by
  rw [hk]
  constructor
  · intro h i x
    exact h ((le_iSup (fun j => LinearMap.range (A j)) i) (LinearMap.mem_range_self (A i) x))
  · intro h
    apply iSup_le
    intro i
    rintro y ⟨x, rfl⟩
    exact h i x

end BMSZ.Theory.LeviExtension.Effective
