import CombUnipotent.LeviExtension.CayleyPathDifference
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Evaluation on all linear functionals forces the two endomorphisms to coincide -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T A B X Y : End ℂ V)

/-- Evaluation on all linear functionals forces the two endomorphisms to coincide. -/
theorem pencil_separation_entry (T A B X Y : End ℂ V)
    (h : ∀ l : Dual ℂ (End ℂ V), l (⁅X,T⁆ + A) = l (⁅Y,T⁆ + B)) :
    ⁅X,T⁆ + A = ⁅Y,T⁆ + B := by
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro l
  exact h l

end BMSZ.Theory.LeviExtension.Effective
