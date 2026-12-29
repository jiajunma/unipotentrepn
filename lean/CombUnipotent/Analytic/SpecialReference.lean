import CombUnipotent.Analytic.SpecialInclusion
import CombUnipotent.Analytic.MatrixPrincipalProfile

/-! # The standard single string in the traceless Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

/-- The standard neutral element, with entries n−1, n−3, …, 1−n. -/
def specialPrincipal (n : ℕ) : SpecialLie (Fin n) :=
  ⟨matrixPrincipal n, matrix_neutral_trace (matrix_string_triple n)⟩

/-- The forward nilpotent of the standard string. -/
def specialRaising (n : ℕ) : SpecialLie (Fin n) :=
  ⟨matrixRaising n, matrix_raising_trace (matrix_string_triple n)⟩

/-- The opposite nilpotent of the standard string. -/
def specialLowering (n : ℕ) : SpecialLie (Fin n) :=
  ⟨matrixLowering n, matrix_lowering_trace (matrix_string_triple n)⟩

end BMSZ.Counting.Analytic
