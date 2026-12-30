import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # Quotient lifting turns the hypothesis into evaluation at b -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B C ι Ω : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- Quotient lifting turns the hypothesis into evaluation at b. -/
theorem formal_graph_entry
    (v : B →+* (ι → MvPowerSeries (Option α) ℂ)) (I : Ideal B)
    [Algebra A (B ⧸ I)] (hj : I ≤ RingHom.ker v) (i : ι)
    (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ a : A, ψ (algebraMap A C a) =
      transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h)) (algebraMap A (B ⧸ I) a) i))
    (a : A) (b : B) (ha : algebraMap A (B ⧸ I) a = Ideal.Quotient.mk I b) :
    ψ (algebraMap A C a) = transverse_series α (v b i) := by
  rw [hψ a, ha]
  rfl

end BMSZ.Theory.LeviExtension.Effective
