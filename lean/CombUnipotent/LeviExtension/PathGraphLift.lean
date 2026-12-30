import CombUnipotent.LeviExtension.TransverseSeriesConstant
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection

/-! # Kernel membership is preserved by composition with the fraction-ring map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable (α : Type) [Finite α] {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (p : B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Kernel membership is preserved by composition with the fraction-ring map. -/
theorem path_graph_lift (I : Ideal B) (hI : I ≤ RingHom.ker p.toRingHom) :
    I ≤ RingHom.ker ((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp p.toRingHom) := by
  intro x hx
  have hx0 : p.toRingHom x = 0 := by
    simpa using hI hx
  rw [RingHom.mem_ker, RingHom.comp_apply, hx0, map_zero]

end BMSZ.Theory.LeviExtension.Effective
