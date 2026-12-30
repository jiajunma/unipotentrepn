import CombUnipotent.LeviExtension.FibreQuotientKernel
import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # The induced fibre equivalence evaluates each representative before taking the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- The induced fibre equivalence evaluates each representative before taking the quotient. -/
theorem fibre_induced_isomorphism (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (P : Submodule Ω M) (R : Submodule Ω Z) (hk : LinearMap.ker e ≤ P)
    (hr : P.map e = R) :
    ∃ w : (M ⧸ P) ≃ₗ[Ω] (Z ⧸ R), ∀ x : M, w (P.mkQ x) = R.mkQ (e x) := by
  have hs : Function.Surjective (R.mkQ.comp e) := R.mkQ_surjective.comp he
  obtain ⟨w, hw⟩ := CompactBase.point_range_quotient (R.mkQ.comp e) hs P
    (fibre_quotient_kernel e P R hk hr)
  refine ⟨w, ?_⟩
  intro x
  simpa using hw x

end BMSZ.Theory.LeviExtension.Effective
