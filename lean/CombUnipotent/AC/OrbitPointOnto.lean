import CombUnipotent.AC.OrbitPoint

/-! # Surjectivity on a fibre from vanishing of the cokernel
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem lift_after_scaling (f : M →ₗ[R] N)
    (h : vanishes J (ModuleCat.of R (N ⧸ f.range))) (y : N) :
    ∃ r ∈ J, ∃ x, f x = r • y := by
  obtain ⟨r, hr, he⟩ := h (f.range.mkQ y)
  change r • f.range.mkQ y = 0 at he
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact ⟨r, hr, he⟩

theorem fibre_onto (f : M →ₗ[R] N) (h : vanishes J (ModuleCat.of R (N ⧸ f.range))) :
    Function.Surjective (fibreMap k J f) := by
  intro z
  obtain ⟨y, rfl⟩ := (pointKernel k J N).mkQ_surjective z
  obtain ⟨r, hr, x, hx⟩ := lift_after_scaling J f h y
  refine ⟨(pointKernel k J M).mkQ x, ?_⟩
  rw [fibre_apply, hx, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact point_relation k J r hr _

end BMSZ.AC.Orbit
