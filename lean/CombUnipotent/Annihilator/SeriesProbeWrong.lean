import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeMiss
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- An incorrect signed parameter contributes no weight. -/
theorem probe_wrong
    (p : Λ → Δ)
    (A : Λ → Finset ι)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (hs : ∀ i j k, k ∈ u j → A i = F j k → p i = p j) :
    ∀ i j, p i ≠ p j → probeWeight (A i) (u j) (F j) (w j) = 0 := by
  intro i j hne
  apply probe_miss (A i) (u j) (F j) (w j)
  intro k hk hEq
  exact hne (hs i j k hk hEq.symm)

end BMSZ.Counting.Continuation.AV.Packet
