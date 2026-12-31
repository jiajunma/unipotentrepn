import CombUnipotent.LeviExtension.CayleyPathDifference
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separate the bracket from the additive terms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T A B X Y : End ℂ V)

/-- Separate the bracket from the additive terms. -/
theorem pencil_separation_base (he : ⁅X,T⁆ + A = ⁅Y,T⁆ + B) :
    A - B = ⁅Y-X,T⁆ := by
  change A - B = (Y - X) * T - T * (Y - X)
  change X * T - T * X + A = Y * T - T * Y + B at he
  rw [sub_mul, mul_sub]
  calc
    A - B = (X * T - T * X + A) - (X * T - T * X) - B := by abel
    _ = (Y * T - T * Y + B) - (X * T - T * X) - B := by rw [he]
    _ = Y * T - X * T - (T * Y - T * X) := by abel

end BMSZ.Theory.LeviExtension.Effective
