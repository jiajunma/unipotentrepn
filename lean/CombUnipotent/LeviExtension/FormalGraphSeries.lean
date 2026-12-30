import CombUnipotent.LeviExtension.FormalGraphEntry
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # The graph entry reduction and common-section identity prove the formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B C ι Ω : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- The graph entry reduction and common-section identity prove the formula. -/
theorem formal_graph_series
    (v : B →+* (ι → MvPowerSeries (Option α) ℂ))
    (g : MvPowerSeries (Option α) ℂ →+* B)
    (I : Ideal B) [Algebra A (B ⧸ I)]
    (hg : common_section v g)
    (hj : I ≤ RingHom.ker v)
    (i : ι)
    (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ a : A, ψ (algebraMap A C a) = transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i))
    (a : A)
    (r : MvPowerSeries (Option α) ℂ)
    (ha : algebraMap A (B ⧸ I) a = Ideal.Quotient.mk I (g r)) :
    ψ (algebraMap A C a) = transverse_series α r := by
  have h := formal_graph_entry α v I hj i ψ hψ a (g r) ha
  rw [hg r i] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
