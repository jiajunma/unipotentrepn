import CombUnipotent.LeviExtension.OrbitChartOperator
import CombUnipotent.LeviExtension.OrbitChartAction
import CombUnipotent.Orbit.Eigenflag.CayleyConjugation
import CombUnipotent.Orbit.Eigenflag.CayleyVariation
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Classical.Cartan

/-! # Every motion commutes with C.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup E] [Module ℂ E] [Finite σ]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : E →ₗ[ℂ] End ℂ V) (N : E → End ℂ V)
    (C : ClassicalSpace V) (A L : End ℂ V)

/-- Every motion commutes with C.S. -/
theorem orbit_chart_linear {E V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℂ E] (d : E →ₗ[ℂ] End ℂ V) (C : ClassicalSpace V) (hd : ∀ y, d y ∈ C.k) : ∀ y, C.S * motion d y = motion d y * C.S := by
  intro y
  have hB : (2 : ℂ)⁻¹ • d y ∈ C.k := C.k.smul_mem _ (hd y)
  have hcomm : C.S * ((2 : ℂ)⁻¹ • d y) = ((2 : ℂ)⁻¹ • d y) * C.S :=
    orbit_chart_operator (C := C) (A := (2 : ℂ)⁻¹ • d y) hB
  change C.S * cayley ((2 : ℂ)⁻¹ • d y) =
    cayley ((2 : ℂ)⁻¹ • d y) * C.S
  exact orbit_chart_action (C := C) (A := (2 : ℂ)⁻¹ • d y) hcomm

end BMSZ.Theory.LeviExtension.Effective
