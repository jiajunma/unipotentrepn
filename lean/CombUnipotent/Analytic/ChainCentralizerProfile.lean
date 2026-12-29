import CombUnipotent.Analytic.ChainCentralizer
import CombUnipotent.Analytic.ChainHomDimension
import CombUnipotent.Analytic.ChainRigidity

/-! # Minimal centralizer dimension and the complete rank profile -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_centralizer_ranks {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hn : IsNilpotent T) :
    finrank ℂ (ker (Neutral.difference T T)) = finrank ℂ V ↔ ∀ k, powerRank T k = finrank ℂ V -
      k := by
  rw [chain_centralizer_kernel hn, chain_principal_kernel_criterion, and_iff_right hn]

end BMSZ.Counting.Analytic
