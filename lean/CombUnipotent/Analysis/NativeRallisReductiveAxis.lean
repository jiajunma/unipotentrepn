import CombUnipotent.Analysis.NativeRallisReductiveSquares

/-! # Uniqueness and evaluation at the identity for the generators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

theorem test_zero (hd : ∀ i, Generates π (M.chart.d i) (D i)) (i : Fin n)
    (x : E) (L : E →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (π (M.chart.d i t) x)) (L (D i x)) 0 := by
  have hz : M.chart.d i 0 = 1 := (M.chart.dir (axis i)).zero
  simpa only [hz,map_one,one_apply_eq_self] using hd i x L 0

theorem unique_generators [SeparatingDual ℂ E] {U : Fin n → E →L[ℂ] E}
    (hd : ∀ i, Generates π (M.chart.d i) (D i)) (hu : ∀ i, Generates π (M.chart.d i) (U i)) :
    D = U := by
  funext i
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact (test_zero hd i x L).unique (test_zero hu i x L)

theorem Model.path_axis (M : Model G R c) (i : Fin n) : M.path (c.a i) = M.chart.d i := by
  rw [Model.path,Model.basis_vector]
  rfl

end BMSZ.Analysis.OpenCell.Reductive
