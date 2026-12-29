import CombUnipotent.Analytic.MatrixFixTransport
import CombUnipotent.Analytic.FamilyMinimum

/-! # Minimality along a conjugacy class of tuples -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_orbit_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) {y : FamilyAlgebra n} (hy : y ∈ adjointOrbit
    (unitData (FamilyAlgebra n)) x) :
    MinimalCentralizer y ↔ MinimalCentralizer x := by
  have hy' := (family_orbit_nilpotent hy).mpr hx
  rw [family_minimal_dimension hy', family_minimal_dimension hx,
    family_fix_dimension y, family_fix_dimension x]
  have heq : (∑ i, finrank ℂ (lieFix (y i))) =
      ∑ i, finrank ℂ (lieFix (x i)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact matrix_fix_orbit (hx i) (family_orbit_iff.mp hy i)
  rw [heq]

end BMSZ.Counting.Analytic
