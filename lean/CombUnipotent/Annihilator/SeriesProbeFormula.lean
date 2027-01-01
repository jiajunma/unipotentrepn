import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRow
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- An entire family of projected columns has the required product form. -/
theorem probe_formula
    (X : Λ → V)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (ht : ∀ i t s, T t s (X i) = χ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F i k) s))
    (A : Λ → Finset ι) :
    ∀ i j, probeMap (A i) T (X j) = probeWeight (A i) (u j) (F j) (w j) • χ (r j) := by
  intro i j
  exact probe_row (A i) T (X j) (u j) (F j) (w j) (χ (r j)) (ht j)

end BMSZ.Counting.Continuation.AV.Packet
