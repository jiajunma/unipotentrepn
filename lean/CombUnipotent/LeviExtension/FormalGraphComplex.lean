import CombUnipotent.LeviExtension.FormalGraphConstant
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # Complex constants are compatible with the transverse graph evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPowerSeries
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {A B C ι Ω : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [Field Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [Algebra ℂ A] [Algebra ℂ C] [Algebra ℂ Ω] [IsScalarTower ℂ A C]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]

/-- Complex constants are compatible with the transverse graph evaluation. -/
theorem formal_graph_complex
    (v : B →+* (ι → MvPowerSeries (Option α) ℂ))
    (g : MvPowerSeries (Option α) ℂ →+* B) (I : Ideal B)
    [Algebra A (B ⧸ I)]
    (hg : common_section v g) (hj : I ≤ RingHom.ker v)
    (i : ι) (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ a : A, ψ (algebraMap A C a) =
      transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h))
        (algebraMap A (B ⧸ I) a) i))
    (hconst : ∀ z : ℂ, algebraMap A (B ⧸ I) (algebraMap ℂ A z) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z))) :
    ∀ z : ℂ, algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (ψ (algebraMap ℂ C z)) = algebraMap ℂ Ω z := by
  intro z
  rw [formal_graph_constant α v g I hg hj i ψ hψ hconst z]
  exact (IsScalarTower.algebraMap_apply ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω z).symm

end BMSZ.Theory.LeviExtension.Effective
