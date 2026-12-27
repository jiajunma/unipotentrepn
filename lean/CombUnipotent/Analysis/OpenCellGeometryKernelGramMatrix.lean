import CombUnipotent.Analysis.OpenCellGeometryKernelGramCover

/-! # Compact and covering factors of the defining group -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open Analysis.OpenCell.Induction.Packing Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
open Analysis.OpenCell.Induction.Gram

theorem Native.cover_graph {M : C.MatrixModel G} [IsTopologicalGroup G]
    (h : M.Native) {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H]
    (p : H →* G) (hc : Continuous p) (ho : Function.Surjective p)
    (hf : IsCompact (p.ker : Set H)) :
    IsProperMap (graph (M.realMatrix.comp p)) := by
  have : T2Space G := h.embedding.isEmbedding.t2Space
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have := Analysis.OpenCell.Induction.Packing.locallyCompact h.proper_realMatrix
  have e : graph (M.realMatrix.comp p) = graph M.realMatrix ∘ p := by
    ext x <;> simp [graph,map_inv p]
  rw [e]
  exact h.proper_graph.comp (proper_cover p hc ho hf)

theorem realMatrix_compact (hn : ∀ v, ‖v‖ ^ 2 = (C.h v v).re)
    {g : G} (hg : g ∈ M.compact) (v : V) : ‖M.realMatrix g v‖ = ‖v‖ := by
  have h : C.h ((M.rep g).val v) ((M.rep g).val v) = C.h v v := by
    have hc := ((M.mem_compact _).mp hg).2 v
    have hj := (M.rep g).property.2 v
    unfold h
    rw [hc,hj]
    exact (M.rep g).property.1 _ _
  have he := (hn (M.realMatrix g v)).trans ((congrArg Complex.re h).trans (hn v).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end BMSZ.ClassicalSpace.MatrixModel
