import CombUnipotent.Analytic.ChainInterpolation
import CombUnipotent.Analytic.ChainHeadDimension

/-! # The unrestricted target in the intertwiner formula -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {T : Module.End ℂ V}
  {H : ℕ → Submodule ℂ V} {m : ℕ}

/-- Coordinates of every intertwiner, without a nilpotence condition on its target. -/
def chainHomEquiv (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (U : Module.End ℂ W) :
    ker (Neutral.difference T U) ≃ₗ[ℂ] ChainValues H m U :=
  LinearEquiv.ofBijective (chainEvaluation hh m U) (chain_evaluation_bijective hh ht U)

end BMSZ.Counting.Analytic
