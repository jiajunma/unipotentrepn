import CombUnipotent.Analytic.ChainLift
import CombUnipotent.Analytic.ChainEquivalence

/-! # Unique factorization of the lift through synthesis -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_extension_realized {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U) :
    ∃! B : V →ₗ[ℂ] W, B.comp (chainSynthesis H m T) = chainLift H m U g := by
  refine ⟨(chainLift H m U g).comp (chainEquiv hh ht).symm.toLinearMap, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change chainLift H m U g ((chainEquiv hh ht).symm (chainEquiv hh ht x)) =
      chainLift H m U g x
    rw [LinearEquiv.symm_apply_apply]
  · intro B hB
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chainEquiv hh ht).surjective v
    have h := DFunLike.congr_fun hB x
    change B (chainEquiv hh ht x) = chainLift H m U g x at h
    change B (chainEquiv hh ht x) =
      chainLift H m U g ((chainEquiv hh ht).symm (chainEquiv hh ht x))
    rw [LinearEquiv.symm_apply_apply]
    exact h

end BMSZ.Counting.Analytic
