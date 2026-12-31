import CombUnipotent.LeviExtension.PencilRankModel

/-! # Evaluating the pencil rank cycle at a listed point returns its coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]

/-- Evaluating the pencil rank cycle at a listed point returns its coefficient. -/
theorem pencil_rank_evaluation {v : SYD.Point} (hv : v ∈ O.points) :
    pencilRankCycle O N v = (finrank ℂ (Fibre N (O.matrix v)) : ℤ) := by
  classical
  unfold pencilRankCycle
  rw [sum_apply]
  rw [Finset.sum_eq_single v]
  · exact Finsupp.single_eq_same
  · intro w hw hwv
    simp [Finsupp.single_apply, hwv, Ne.symm hwv]
  · intro h
    exact (h hv).elim

end BMSZ.Theory.LeviExtension.Effective
