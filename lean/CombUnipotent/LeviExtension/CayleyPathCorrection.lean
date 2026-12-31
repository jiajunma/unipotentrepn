import CombUnipotent.LeviExtension.SeriesPathCorrection
import CombUnipotent.LeviExtension.CayleyPathExistence
import CombUnipotent.LeviExtension.CayleyPathOrigin
import CombUnipotent.LeviExtension.CayleyPathPoint
import CombUnipotent.LeviExtension.CayleyPathZero
import CombUnipotent.LeviExtension.CayleyPathProjection
import CombUnipotent.LeviExtension.CayleyPathBase
import CombUnipotent.LeviExtension.SignedPencilAction
import CombUnipotent.LeviExtension.SignedPencilCoordinate

/-! # Construct the formal transverse matrix expansion and its correcting substitution from the ordinary Cayley family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V U Y α : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] [Finite α]
    (w : U ≃ₗ[ℂ] (α → ℂ)) (e : (U × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (d : U × ℂ →ₗ[ℂ] End ℂ V) (N : U × ℂ → End ℂ V)
    (j : End ℂ V →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] U) (A : End ℂ V)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct the formal transverse matrix expansion and its correcting substitution from the ordinary Cayley family. -/
theorem cayley_path_correction
    (he : ∀ y : U × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hd : ∀ y, p (j ⁅d y,N 0⁆) = y.1)
    (hv : ∀ a : Option α → TrivSqZeroExt ℂ ℂ,
      local_point a → (∀ i, (a i).fst = 0) → variation e a N ((a none).snd • A)) :
    ∃ (D : MvPowerSeries (Option α) ℂ ⊗[ℂ] Y)
      (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ),
      (∀ l : Dual ℂ Y, rational_value e MvPowerSeries.X
        (fun y ↦ l (j (conjugated (motion d y) (N y) - N 0))) (read l D)) ∧
      r (MvPowerSeries.X none) = MvPowerSeries.X () ∧
      (origin Unit ℂ).comp r = origin (Option α) ℂ ∧
      (origin Unit ℂ).toLinearMap.rTensor Y (r.toLinearMap.rTensor Y D) = 0 ∧
      ∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
        (p.lTensor (MvPowerSeries Unit ℂ) (r.toLinearMap.rTensor Y D)) = 0 := by
  let F : U × ℂ → Y := fun y ↦ j (conjugated (motion d y) (N y) - N 0)
  have hvar (a : Option α → TrivSqZeroExt ℂ ℂ) (hx : local_point a)
      (ha : ∀ i, (a i).fst = 0) :
      variation e a F
        (j (⁅d (affine_direction e a), N 0⁆ + (a none).snd • A)) := by
    exact signed_pencil_action e d N j A a hx ha (hv a hx ha)
  have hreg : regular_vector e F :=
    (hvar 0 (local_point.zero _) (fun _ => rfl)).regular
  obtain ⟨D, hD⟩ := cayley_path_existence e F hreg
  have hF0 : F 0 = 0 := cayley_path_base d N j
  have hzero := cayley_path_origin e F D hD hF0
  obtain ⟨r, hr⟩ := series_path_correction p w D hzero (w (p (j A))) (by
    intro u hu i
    let a : Option α → TrivSqZeroExt ℂ ℂ := fun i ↦ u (MvPowerSeries.X i)
    have hx : local_point a := cayley_path_point u
    have ha : ∀ i, (a i).fst = 0 := cayley_path_zero u hu
    have hp := cayley_path_projection e F D hD u _ (hvar a hx ha) p
      ((LinearMap.proj i).comp w.toLinearMap)
    have hc := signed_pencil_coordinate (w := w) (e := e) (d := d)
      (N := N) (j := j) (p := p) (A := A) (a := a) he hd i
    refine hp.trans ?_
    simpa [a] using hc)
  refine ⟨D, r, ?_, hr⟩
  simpa only [F] using hD

end BMSZ.Theory.LeviExtension.Effective
