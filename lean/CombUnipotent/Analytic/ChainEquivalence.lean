import CombUnipotent.Analytic.ChainSynthesis
import CombUnipotent.Analytic.ChainTriples

/-! # Transport of the canonical string operators -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V}

/-- The coordinates are specified by the heads and a nilpotence bound. -/
def chainEquiv (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) :
    ChainSpace H m ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (chainSynthesis H m T) (chain_synthesis_bijective hh ht)

/-- Transport the grading of each string to the given vector space. -/
def chainGrading (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) : Module.End ℂ V :=
  (chainEquiv hh ht).conj (chainWeight H m)

/-- Transport the lowering operator, including its quadratic coefficients. -/
def chainLowering (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) : Module.End ℂ V :=
  (chainEquiv hh ht).conj (chainDown H m)

end BMSZ.Counting.Analytic
