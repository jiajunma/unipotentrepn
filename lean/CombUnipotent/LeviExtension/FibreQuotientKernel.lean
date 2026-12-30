import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # The preimage of the residual relations is the original subspace of relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- The preimage of the residual relations is the original subspace of relations. -/
theorem fibre_quotient_kernel (e : M →ₗ[Ω] Z) (P : Submodule Ω M)
    (R : Submodule Ω Z) (hk :
    LinearMap.ker e ≤ P) (hr : P.map e = R) : LinearMap.ker (R.mkQ.comp e) = P := by
  apply le_antisymm
  · intro x hx
    have hx' : (R.mkQ.comp e) x = 0 := LinearMap.mem_ker.mp hx
    have hxR : e x ∈ R := by
      have hmem : e x ∈ LinearMap.ker R.mkQ := by
        apply LinearMap.mem_ker.mpr
        simpa using hx'
      rw [Submodule.ker_mkQ] at hmem
      exact hmem
    have hmap : e x ∈ P.map e := by
      rw [hr]
      exact hxR
    rcases hmap with ⟨p, hp, hpe⟩
    have hxp : x - p ∈ LinearMap.ker e := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← hpe, sub_self]
    simpa using P.add_mem (hk hxp) hp
  · intro x hx
    apply LinearMap.mem_ker.mpr
    have hxR : e x ∈ R := by
      rw [← hr]
      exact ⟨x, hx, rfl⟩
    have hmem : e x ∈ LinearMap.ker R.mkQ := by
      rw [Submodule.ker_mkQ]
      exact hxR
    have hmk : R.mkQ (e x) = 0 := LinearMap.mem_ker.mp hmem
    simpa using hmk

end BMSZ.Theory.LeviExtension.Effective
