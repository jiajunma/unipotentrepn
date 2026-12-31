import CombUnipotent.LeviExtension.PencilRankModel

/-! # The pencil rank cycle vanishes outside O.points -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]

/-- The pencil rank cycle vanishes outside O.points. -/
theorem pencil_rank_zero {v : SYD.Point} (hv : v ∉ O.points) : pencilRankCycle O N v = 0 := by
  classical
  rw [pencilRankCycle, sum_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hwv : w ≠ v := by
    intro h
    subst w
    exact hv hw
  simp [Finsupp.single_apply, hwv, Ne.symm hwv]

end BMSZ.Theory.LeviExtension.Effective
