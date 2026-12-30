import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # The coordinate map evaluates to X on none and to zero on some -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The coordinate map evaluates to X on none and to zero on some. -/
theorem path_series_coordinate (ht : p (g (X none)) = X ())
    (hw : ∀ i : α, p (g (X (some i))) = 0) :
    ∀ i : Option α, (p.comp g) (X i) = i.elim (X () : MvPowerSeries Unit ℂ) (fun _ ↦ 0) := by
  intro i
  cases i with
  | none =>
      simpa [AlgHom.comp_apply] using ht
  | some i =>
      simpa [AlgHom.comp_apply] using hw i

end BMSZ.Theory.LeviExtension.Effective
