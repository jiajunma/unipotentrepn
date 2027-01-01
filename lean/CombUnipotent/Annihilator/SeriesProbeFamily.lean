import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeIndependent
import CombUnipotent.Annihilator.SeriesProbeFormula
import CombUnipotent.Annihilator.SeriesProbeWrong
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- A surviving sign coefficient and independent residual traces separate the induction parameters. -/
theorem probe_family (X : Λ → V)
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (ht : ∀ i t s, T t s (X i) = χ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F i k) s))
    (p : Λ → Δ)
    (A : Λ → Finset ι)
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hs : ∀ i j k, k ∈ u j → A i = F j k → p i = p j)
    (hn : ∀ i, probeWeight (A i) (u i) (F i) (w i) ≠ 0)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ X := by
  exact probe_independent X p r χ (fun i ↦ probeMap (A i) T)
    (fun i j ↦ probeWeight (A i) (u j) (F j) (w j))
    (probe_formula X r χ T u F w ht A) hd hn (probe_wrong p A u F w hs) hi

end BMSZ.Counting.Continuation.AV.Packet
