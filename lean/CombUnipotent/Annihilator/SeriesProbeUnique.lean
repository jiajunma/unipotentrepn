import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- An assignment with unique matching sign contributes its exact weight. -/
theorem probe_unique
    (A : Finset ι)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (l : κ)
    (hl : l ∈ u)
    (he : A = F l)
    (hu : ∀ k ∈ u, A = F k → k = l) :
    probeWeight A u F w = w l := by
  unfold probeWeight
  refine (Finset.sum_eq_single l ?_ ?_).trans ?_
  · intro k hk hkl
    have hne : A ≠ F k := by
      intro h
      exact hkl (hu k hk h)
    simp [hne]
  · intro h
    exact absurd hl h
  · simp [he]

end BMSZ.Counting.Continuation.AV.Packet
