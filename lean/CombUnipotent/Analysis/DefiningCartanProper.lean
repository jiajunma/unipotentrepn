import CombUnipotent.Analysis.DefiningCartanClosed
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Properness of canonical Cartan coordinates and mass -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open Analysis Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) (R : RootDensity.Signature) (hf : R.Fits C)

theorem entry_bound (hf : R.Fits C) (g : G) (i j : Fin (Module.finrank ℂ V)) :
    ‖M.matrix g i j‖ ^ 2 ≤ Weights.moments R.copies R.zeroWeights (M.coord R hf g) 1 := by
  rw [← M.frobenius R hf]
  exact (single_le_sum (f := fun k ↦ ‖M.matrix g k j‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun l ↦ ∑ k, ‖M.matrix g k l‖ ^ 2)
      (fun l _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _) (mem_univ j))

namespace Native
variable {M} (h : M.Native)

include h in
theorem proper_coord (hf : R.Fits C) : IsProperMap (M.coord R hf) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨h.continuous_coord R hf,?_⟩
  intro K hK
  have hc : Continuous fun t : Analysis.Coord R.rank ↦
      Weights.moments R.copies R.zeroWeights t 1 :=
    (continuous_apply 1).comp (Weights.continuous_moments _ _)
  obtain ⟨B,hB⟩ := (hK.image hc).bddAbove
  refine h.compact_of_bound (hK.isClosed.preimage (h.continuous_coord R hf)) (B+1)
    (fun g hg i j ↦ ?_)
  have he := (M.entry_bound R hf g i j).trans (hB (Set.mem_image_of_mem _ hg))
  nlinarith [sq_nonneg (‖M.matrix g i j‖-1)]

include h in
theorem continuous_mass (hf : R.Fits C) : Continuous fun g ↦ mass (M.coord R hf g) := by
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp (h.continuous_coord R hf)).abs

include h in
theorem compact_mass (hf : R.Fits C) (B : ℝ) :
    IsCompact {g | mass (M.coord R hf g) ≤ B} := by
  have hc := (h.proper_coord R hf).isCompact_preimage
    (isCompact_Icc (a := fun _ ↦ -B) (b := fun _ ↦ B))
  refine hc.of_isClosed_subset (isClosed_le (h.continuous_mass R hf) continuous_const) ?_
  intro g hg
  have hx (i) : |M.coord R hf g i| ≤ B :=
    (single_le_sum (f := fun j ↦ |M.coord R hf g j|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ i)).trans hg
  exact ⟨fun i ↦ (abs_le.mp (hx i)).1,fun i ↦ (abs_le.mp (hx i)).2⟩

include h in
theorem proper_mass (hf : R.Fits C) : IsProperMap (fun g ↦ mass (M.coord R hf g)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨h.continuous_mass R hf,?_⟩
  intro K hK
  obtain ⟨B,hB⟩ := hK.bddAbove
  exact (h.compact_mass R hf B).of_isClosed_subset
    (hK.isClosed.preimage (h.continuous_mass R hf)) fun g hg ↦ hB hg

end Native
end BMSZ.ClassicalSpace.MatrixModel
