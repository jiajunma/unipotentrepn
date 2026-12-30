import CombUnipotent.LeviExtension.FormalGraphParameter
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # The parameter value maps to a nonzero element of Ω -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

/-- The parameter value maps to a nonzero element of Ω. -/
theorem formal_graph_value (α : Type) [Finite α] {A B C ι Ω : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A C] [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω] (v : B →+* (ι → MvPowerSeries (Option α) ℂ)) (g : MvPowerSeries (Option α) ℂ →+* B) (I : Ideal B) [Algebra A (B ⧸ I)] (hg : common_section v g) (hj : I ≤ RingHom.ker v) (i : ι) (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ)) (hψ : ∀ a : A, ψ (algebraMap A C a) = transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i)) (s : A) (hs : algebraMap A (B ⧸ I) s = Ideal.Quotient.mk I (g (MvPowerSeries.X none))) : algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (ψ (algebraMap A C s)) ≠ 0 := by
  have hparam : ψ (algebraMap A C s) =
      transverse_series α (MvPowerSeries.X none) :=
    formal_graph_parameter α v g I hg hj i ψ hψ s hs
  have hne : ψ (algebraMap A C s) ≠ 0 := by
    rw [hparam]
    exact (transverse_series_values α).1
  intro hzero
  apply hne
  apply (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).injective
  simpa using hzero

end BMSZ.Theory.LeviExtension.Effective
