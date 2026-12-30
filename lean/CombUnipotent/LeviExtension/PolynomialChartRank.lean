import CombUnipotent.LeviExtension.PolynomialChartTower
import CombUnipotent.LeviExtension.PolynomialChartModule
import CombUnipotent.LeviExtension.TransverseFibreRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The polynomial chart fibre rank agrees with the puncture rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P A C D F Ω N : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module D N]

/-- The polynomial chart fibre rank agrees with the puncture rank. -/
theorem polynomial_chart_rank
    (π : P →+* A) (hπ : Function.Surjective π) (γ : A →+* D) (s : A)
    [IsLocalization.Away s C] (hγ : IsUnit (γ s)) (f : P →+* D)
    (hf : ∀ p : P, γ (π p) = f p) (ψ : C →+* F) (α : P →+* Ω)
    (hα : ∀ p : P, algebraMap F Ω (ψ (algebraMap A C (π p))) = α p) :
    letI : Algebra P A := π.toAlgebra;
    letI : Module P N := Module.compHom N f;
    letI : Module A N := Module.compHom N γ;
    letI : Module C N := Module.compHom N (IsLocalization.Away.lift (S := C) (g := γ) s hγ);
    letI : Algebra P Ω := α.toAlgebra;
    BMSZ.Orbit.Eigenflag.puncture_rank N ψ = Module.finrank Ω (Ω ⊗[P] N) := by
  letI : Algebra P A := π.toAlgebra
  letI : Module P N := Module.compHom N f
  letI : Module A N := Module.compHom N γ
  letI : Module C N :=
    Module.compHom N (IsLocalization.Away.lift (S := C) (g := γ) s hγ)
  letI : Algebra P Ω := α.toAlgebra
  have hPAN : IsScalarTower P A N := by
    exact polynomial_chart_tower (N := N) π γ f hf
  have hACN : IsScalarTower A C N := by
    exact polynomial_chart_module (N := N) (C := C) γ s hγ
  refine @transverse_fibre_rank P A C F Ω N
    (inferInstance : CommRing P)
    (inferInstance : CommRing A)
    (inferInstance : CommRing C)
    (inferInstance : Algebra P A)
    (inferInstance : Algebra A C)
    (inferInstance : Field F)
    (inferInstance : Field Ω)
    (inferInstance : Algebra F Ω)
    (inferInstance : AddCommGroup N)
    (inferInstance : Module P N)
    (inferInstance : Module A N)
    (inferInstance : Module C N)
    hPAN hACN ?_ s (inferInstance : IsLocalization.Away s C) ψ α ?_
  · change Function.Surjective π
    exact hπ
  · intro p
    change algebraMap F Ω (ψ (algebraMap A C (π p))) = α p
    exact hα p

end BMSZ.Theory.LeviExtension.Effective
