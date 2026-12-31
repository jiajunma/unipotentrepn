import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.CayleyPathValue
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # The projected Cayley reading has the prescribed second component -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- The projected Cayley reading has the prescribed second component. -/
theorem cayley_path_projection
    (hD : ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l D))
    (u : MvPowerSeries σ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (x : V) (h : variation e (fun j : σ ↦ u (MvPowerSeries.X j)) F x)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (p : V →ₗ[ℂ] Y) (l : Dual ℂ Y) :
    (u (read l (p.lTensor (MvPowerSeries σ ℂ) D))).snd = l (p x) := by
  have hvalue : ∀ q : Dual ℂ V, (u (read q D)).snd = q x := by
    intro q
    have hEq := rational_value.unique (local_point.series σ |>.map u) ((hD q).map u) (h q)
    have hs := congrArg TrivSqZeroExt.snd hEq
    simpa using hs
  rw [read_map p l D]
  simpa using hvalue (l.comp p)

end BMSZ.Theory.LeviExtension.Effective
