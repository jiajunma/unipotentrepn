import CombUnipotent.Analysis.OpenCellGeometryKernelGramForm

/-! # Realification in the polar metric, also for central covers -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open Analysis.OpenCell.Induction.Packing Topology
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G]
  {M : C.MatrixModel G}

theorem Native.realization [IsTopologicalGroup G] (h : M.Native)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H]
    (p : H →* G) (hc : Continuous p) (ho : Function.Surjective p)
    (hf : IsCompact (p.ker : Set H)) :
    let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
    let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
    let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
    let _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
    let B := M.realMatrix.comp p
    IsProperMap (graph B) ∧
      (∀ g x y, ⟪B g x,form C (B g y)⟫_ℝ = ⟪x,form C y⟫_ℝ) ∧
      (∀ g, p g ∈ M.compact → ∀ x, ‖B g x‖ = ‖x‖) := by
  intro _ _ _ _ B
  have hh (x y : V) : ⟪x,y⟫_ℝ = (C.h y x).re := rfl
  exact ⟨h.cover_graph p hc ho hf,fun g ↦ M.realMatrix_form hh (p g),
    fun _ hg ↦ M.realMatrix_isometric hh hg⟩

end BMSZ.ClassicalSpace.MatrixModel
