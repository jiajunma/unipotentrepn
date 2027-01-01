import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- An absent monomial has zero total weight. -/
theorem probe_miss
    (A : Finset ι)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (h : ∀ k ∈ u, F k ≠ A) :
    probeWeight A u F w = 0 := by
  unfold probeWeight
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (Ne.symm (h k hk))

end BMSZ.Counting.Continuation.AV.Packet
