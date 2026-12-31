import CombUnipotent.LeviExtension.CayleyPathEntry
import CombUnipotent.LeviExtension.CorrectedPathEntry
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Specialize the rational values and identify each reading -/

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

/-- Specialize the rational values and identify each reading. -/
theorem cayley_path_specialize {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V) (U : Submodule ℂ V) (j : V →ₗ[ℂ] ↥U) (D : MvPowerSeries σ ℂ ⊗[ℂ] ↥U) {R : Type} [CommRing R] [Algebra ℂ R] (u : MvPowerSeries σ ℂ →ₐ[ℂ] R) (hj : j.comp U.subtype = LinearMap.id) (hF : near_zero e (fun y ↦ F y ∈ U)) (hD : ∀ l : Dual ℂ ↥U, rational_value e MvPowerSeries.X (fun y ↦ l (j (F y))) (read l D)) : ∀ l : Dual ℂ V, rational_value e (fun i : σ ↦ u (MvPowerSeries.X i)) (fun y ↦ l (F y)) (read l (u.toLinearMap.rTensor V (U.subtype.lTensor (MvPowerSeries σ ℂ) D))) := by
  intro l
  let lU : Dual ℂ ↥U := l.comp U.subtype
  have hnear : near_zero e (fun y ↦ lU (j (F y)) = l (F y)) := by
    exact near_zero.mono hF (fun y hy ↦ by
      let z : ↥U := ⟨F y, hy⟩
      have hz : j (U.subtype z) = z := by
        exact congrArg (fun k : ↥U →ₗ[ℂ] ↥U ↦ k z) hj
      have hval : U.subtype z = F y := rfl
      have hz' : j (F y) = z := by
        rw [← hval]
        exact hz
      change l (U.subtype (j (F y))) = l (F y)
      calc
        l (U.subtype (j (F y))) = l (U.subtype z) :=
          congrArg (fun w : ↥U ↦ l (U.subtype w)) hz'
        _ = l (F y) := congrArg l hval)
  have hnear' : near_zero e (fun y ↦ l (F y) = lU (j (F y))) :=
    near_zero.mono hnear (fun y hy ↦ hy.symm)
  have hbase : rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read lU D) := by
    first | exact (hD lU).congr hnear | exact (hD lU).congr hnear'
  have hread : read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D) = read lU D := by
    exact read_map U.subtype l D
  have hcorr := corrected_path_entry u (U.subtype.lTensor (MvPowerSeries σ ℂ) D) l
    (read l (U.subtype.lTensor (MvPowerSeries σ ℂ) D)) rfl
  rw [hcorr, hread]
  exact hbase.map u

end BMSZ.Theory.LeviExtension.Effective
