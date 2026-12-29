import CombUnipotent.Symmetric.MarkedRealNilpotent
import CombUnipotent.Annihilator.HarishChandra

/-! # The real form convention of Counting §4 -/

namespace BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

open BMSZ.Counting.Continuation.AV

variable (D : LieData) [LieAlgebra ℝ D.L] (R : LieSubalgebra ℝ D.L)

theorem realForm_iff : D.RealForm (R : Set D.L) ↔ IsForm R := Iff.rfl

theorem cartan_iff_of_realForm [IsScalarTower ℝ ℂ D.L]
    (h : D.RealForm (R : Set D.L)) (A : LieSubalgebra ℝ R) :
    A.IsCartanSubalgebra ↔ (complexify A).IsCartanSubalgebra :=
  cartan_iff A ((realForm_iff D R).mp h)

end BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
