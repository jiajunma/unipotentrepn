import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzIsometry
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Topological hypotheses from the proper graph and the base charts -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing

theorem locallyCompact {G D : Type*} [TopologicalSpace G] [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] {f : G → D} (h : IsProperMap f) :
    WeaklyLocallyCompactSpace G :=
  ⟨fun x ↦ ⟨_,h.isCompact_preimage (isCompact_closedBall (f x) 1),
    h.continuous.continuousAt (closedBall_mem_nhds (f x) one_pos)⟩⟩

theorem baire {H I Y₀ V : Type*} [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {pr : H → Y₀} (P : Bundle pr I V) : BaireSpace Y₀ := by
  have : WeaklyLocallyCompactSpace Y₀ := by
    constructor
    intro y
    obtain ⟨i,hi⟩ := P.cover y
    refine ⟨_,(isCompact_closedBall (P.z i y) 1).image (P.projection i),?_⟩
    have hu := (P.isOpen i).mem_nhds hi
    filter_upwards [hu,(P.coord i).continuousAt hu (closedBall_mem_nhds _ one_pos)] with x hx hz
    exact ⟨_,hz,P.target _ _ hx⟩
  infer_instance

end Packing
end BMSZ.Analysis.OpenCell.Induction
