import CombUnipotent.AC.OrbitPointOnto

/-! # Clear denominators in the relations of the target fibre
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem lift_relation (hc : ∀ r ∈ J, ∀ s ∈ J, Commute r s) (f : M →ₗ[R] N)
    (h : vanishes J (ModuleCat.of R (N ⧸ f.range))) (y : N)
    (hy : y ∈ pointKernel k J N) :
    ∃ r ∈ J, ∃ x ∈ pointKernel k J M, f x = r • y := by
  unfold pointKernel at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, z, rfl⟩ := hy
    obtain ⟨r, hr, x, hx⟩ := lift_after_scaling J f h z
    refine ⟨r, hr, s • x - x, point_relation k J s hs _, ?_⟩
    rw [map_sub, map_smul, hx, smul_sub, ← mul_smul, (hc s hs r hr).eq, mul_smul]
  | zero =>
    exact ⟨1, J.one_mem, 0, Submodule.zero_mem _, by simp⟩
  | add y z _ _ ih ik =>
    obtain ⟨r, hr, x, hx, ex⟩ := ih
    obtain ⟨s, hs, u, hu, eu⟩ := ik
    refine ⟨s * r, J.mul_mem hs hr, s • x + r • u,
      (pointKernel k J M).add_mem (point_stable k J s hs hx) (point_stable k J r hr hu), ?_⟩
    rw [map_add, map_smul, map_smul, ex, eu, ← mul_smul, ← mul_smul,
      (hc r hr s hs).eq, smul_add]
  | smul a y _ ih =>
    obtain ⟨r, hr, x, hx, ex⟩ := ih
    refine ⟨r, hr, a • x, (pointKernel k J M).smul_mem a hx, ?_⟩
    rw [← IsScalarTower.algebraMap_smul R a x, map_smul, ex,
      ← IsScalarTower.algebraMap_smul R a y, ← mul_smul, Algebra.commutes, mul_smul]

end BMSZ.AC.Orbit
