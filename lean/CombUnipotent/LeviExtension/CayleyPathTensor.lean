import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.CayleyPathRead
import CombUnipotent.LeviExtension.CayleyPathPolynomial
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Substitution of the linear coordinate polynomial proves rationality of the read series -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (b : V ≃ₗ[ℂ] (ι → ℂ)) (F : E → V)
variable (z : ι → MvPowerSeries σ ℂ)

/-- Substitution of the linear coordinate polynomial proves rationality of the read series. -/
theorem cayley_path_tensor
    (hz : ∀ i, rational_value e MvPowerSeries.X (fun y ↦ b (F y) i) (z i)) :
    ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y))
      (read l (∑ i, (z i) ⊗ₜ[ℂ] (b.symm (Pi.basisFun ℂ ι i)))) := by
  intro l
  rw [cayley_path_read (b := b) (z := z) (l := l)]
  exact cayley_path_polynomial (e := e) (b := b) (F := F) (z := z) (hz := hz) (l := l)

end BMSZ.Theory.LeviExtension.Effective
