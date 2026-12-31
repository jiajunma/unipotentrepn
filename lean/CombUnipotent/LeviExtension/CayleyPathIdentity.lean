import CombUnipotent.LeviExtension.CayleyPathSpecialize
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Equality follows by comparing all rational coordinate readings -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (U : Submodule ℂ V) (j : V →ₗ[ℂ] ↥U)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] ↥U)
    {R : Type} [CommRing R] [Algebra ℂ R] (u : MvPowerSeries σ ℂ →ₐ[ℂ] R)

/-- Equality follows by comparing all rational coordinate readings. -/
theorem cayley_path_identity
    (hj : j.comp U.subtype = LinearMap.id)
    (hF : near_zero e (fun y ↦ F y ∈ U))
    (hD : ∀ l : Dual ℂ ↥U, rational_value e MvPowerSeries.X (fun y ↦ l (j (F y))) (read l D))
    (Z : R ⊗[ℂ] V)
    (hZ : ∀ l : Dual ℂ V, rational_value e (fun i : σ ↦ u (MvPowerSeries.X i)) (fun y ↦ l (F y)) (read l Z)) :
    u.toLinearMap.rTensor V (U.subtype.lTensor (MvPowerSeries σ ℂ) D) = Z := by
  apply read_ext
  intro l
  have h0 := hD (l.comp U.subtype)
  have hnear : near_zero e (fun y ↦ (l.comp U.subtype) (j (F y)) = l (F y)) :=
    near_zero.mono hF (fun y hy => by
      have hv0 := congrArg (fun g : ↥U →ₗ[ℂ] ↥U => g (⟨F y, hy⟩ : ↥U)) hj
      have hv : j (F y) = (⟨F y, hy⟩ : ↥U) := by
        simpa using hv0
      have hU : U.subtype (j (F y)) = F y := by
        have hUv := congrArg (fun z : ↥U => U.subtype z) hv
        simpa using hUv
      exact congrArg (fun z : V => l z) hU)
  have h1 := h0.congr hnear
  rw [← read_map U.subtype l D] at h1
  have hu : rational_value e (fun i : σ ↦ u (MvPowerSeries.X i))
      (fun y ↦ l (F y))
      (u (read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D))) := h1.map u
  have hval : u (read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D)) = read l Z :=
    rational_value.unique ((local_point.series σ).map u) hu (hZ l)
  exact (corrected_path_entry u (U.subtype.lTensor (MvPowerSeries σ ℂ) D) l
    (read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D)) rfl).trans hval

end BMSZ.Theory.LeviExtension.Effective
