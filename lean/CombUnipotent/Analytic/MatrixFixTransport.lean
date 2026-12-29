import CombUnipotent.Analytic.ChainRankBounds
import CombUnipotent.Analytic.ChainBoundary
import CombUnipotent.Analytic.ChainCentralizer
import CombUnipotent.Analytic.MatrixCompletion
import CombUnipotent.Analytic.MatrixOrbitProfile
import CombUnipotent.Analytic.PrincipalWitness

/-! # Fixed dimension along a nilpotent conjugacy orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_fix_orbit {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) {Y : Matrix ι ι ℂ} (hy : Y ∈ adjointOrbit (unitData (Matrix ι ι ℂ)) X) :
    finrank ℂ (lieFix Y) = finrank ℂ (lieFix X) := by
  rw [matrix_chain_fix_dimension Y, matrix_chain_fix_dimension X]
  exact ((chain_centralizer_equality (T := Matrix.toLin' X) (U := Matrix.toLin' Y)
    ((matrix_chain_nilpotent_iff X).mpr hn)
    (fun i => (chain_orbit_profile (matrix_orbit_linear.mp hy) i).le)).mpr
      (matrix_orbit_linear.mp hy)).symm

end BMSZ.Counting.Analytic
