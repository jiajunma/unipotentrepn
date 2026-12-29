import CombUnipotent.Theory.JAMSClassicalIdeals

/-! # The radical of the matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open LieAlgebra LieModule

theorem matrix_reductive (f : Family) (n : ℕ) :
    LieAlgebra.radical ℂ (f.Lie n) = LieAlgebra.center ℂ (f.Lie n) := by
  refine le_antisymm ?_ (LieAlgebra.center_le_radical ℂ (f.Lie n))
  refine solvable_step_descent (L := f.Lie n) ?_ (LieAlgebra.radical ℂ (f.Lie n))
  intro I hI
  refine commuting_ideal_central (L := f.Lie n) (matrix_ideal_lift (f := f) (n := n)) I ?_
  intro x y hx hy
  exact central_derived_commute (L := f.Lie n) (matrix_ideal_lift (f := f) (n := n)) I hI hx hy

theorem solvable_matrix_ideal {f : Family} {n : ℕ} (I : LieIdeal ℂ (f.Lie n))
    [LieAlgebra.IsSolvable I] :
    ∀ x ∈ I, ∀ y : f.Lie n, ⁅y,x⁆ = 0 := by
  have hstep : ∀ J : LieIdeal ℂ (f.Lie n), ⁅J, J⁆ ≤ LieAlgebra.center ℂ (f.Lie n) →
      J ≤ LieAlgebra.center ℂ (f.Lie n) := by
    intro J hJ
    apply commuting_ideal_central matrix_ideal_lift J
    intro x y hx hy
    exact central_derived_commute matrix_ideal_lift J hJ hx hy
  have hI := solvable_step_descent hstep I
  intro x hx y
  exact (LieModule.mem_maxTrivSubmodule ℂ (f.Lie n) (f.Lie n) x).mp (hI hx) y

end BMSZ.Theory.Paper.JAMS.Family
