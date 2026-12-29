import CombUnipotent.Analytic.MatrixFixTransport
import CombUnipotent.Analytic.FamilyGeometry
import CombUnipotent.Analytic.FamilyStandard
import CombUnipotent.Analytic.MatrixPrincipalOrbit

/-! # Invariance of the product centralizer dimension under conjugacy -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_centralizer_orbit {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) {y : FamilyAlgebra n} (hy : y ∈ adjointOrbit
    (unitData (FamilyAlgebra n)) x) :
    finrank ℂ (lieFix y) = finrank ℂ (lieFix x) := by
  rw [family_fix_dimension y, family_fix_dimension x]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact matrix_fix_orbit (hx i) (family_orbit_iff.mp hy i)

end BMSZ.Counting.Analytic
