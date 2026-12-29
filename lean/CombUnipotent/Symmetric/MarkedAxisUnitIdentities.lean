import CombUnipotent.Symmetric.MarkedMonomialLie
import CombUnipotent.Symmetric.MarkedRootAction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Coordinate projection identities and smooth evaluation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
open scoped ContDiff Manifold
attribute [local instance 100] LieRing.ofAssociativeRing

theorem coordinate_diagonal_basis {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Basis (Fin n) ℂ V) (i : Fin n) (z : ℂ) (j : Fin n) :
    diag B (coordRay i z) (B j) =
      B j + (Complex.exp z - 1) • (basisAxis B i).val (B j) := by
  rw [diag_apply]
  by_cases h : j = i
  · subst j
    have hv : (basisAxis B i).val (B i) = B i := by
      change proj B i (B i) = B i
      exact proj_self B i
    rw [hv, coordRay, Pi.mulSingle_eq_same]
    change Complex.exp z • B i = B i + (Complex.exp z - 1) • B i
    rw [sub_smul, one_smul ℂ]
    abel
  · rw [coordinate_basis B (basisAxis B i) j, coordinate_axis]
    simp [coordRay, Pi.mulSingle_apply, h, Ne.symm h, one_smul ℂ]

end BMSZ.Counting.Symmetric.Marked.Cartan
