import CombUnipotent.LeviExtension.PencilSeparationEntry
import CombUnipotent.LeviExtension.PencilSeparationBase
import CombUnipotent.LeviExtension.CayleyPathDifference
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separate the two vectors by a complex linear functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T A B X Y : End ℂ V)

/-- Separate the two vectors by a complex linear functional. -/
theorem pencil_separation_vector (hne : ∀ Z : End ℂ V, A - B ≠ ⁅Z,T⁆) : ∃ l : Dual ℂ (End ℂ V), l (⁅X,T⁆ + A) ≠ l (⁅Y,T⁆ + B) := by
  classical
  by_contra hn
  have h : ∀ l : Dual ℂ (End ℂ V), l (⁅X, T⁆ + A) = l (⁅Y, T⁆ + B) := by
    intro l
    by_contra hl
    exact hn ⟨l, hl⟩
  have he : ⁅X, T⁆ + A = ⁅Y, T⁆ + B :=
    pencil_separation_entry (T := T) (A := A) (B := B) (X := X) (Y := Y) h
  have hab : A - B = ⁅Y - X, T⁆ :=
    pencil_separation_base (T := T) (A := A) (B := B) (X := X) (Y := Y) he
  exact hne (Y - X) hab

end BMSZ.Theory.LeviExtension.Effective
