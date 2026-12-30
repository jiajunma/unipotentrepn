import CombUnipotent.LeviExtension.FormalGraphSeries
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # The graph parameter identifies the transverse series at X none -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B C ι Ω : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- The graph parameter identifies the transverse series at X none. -/
theorem formal_graph_parameter (v : B →+* (ι → MvPowerSeries (Option α) ℂ))
    (g : MvPowerSeries (Option α) ℂ →+* B)
    (I : Ideal B) [Algebra A (B ⧸ I)]
    (hg : common_section v g) (hj : I ≤ RingHom.ker v)
    (i : ι) (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ a : A, ψ (algebraMap A C a) =
      transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i))
    (s : A)
    (hs : algebraMap A (B ⧸ I) s =
      Ideal.Quotient.mk I (g (MvPowerSeries.X none : MvPowerSeries (Option α) ℂ))) :
    ψ (algebraMap A C s) =
      transverse_series α (MvPowerSeries.X none : MvPowerSeries (Option α) ℂ) := by
  exact formal_graph_series α v g I hg hj i ψ hψ s (MvPowerSeries.X none) hs

end BMSZ.Theory.LeviExtension.Effective
