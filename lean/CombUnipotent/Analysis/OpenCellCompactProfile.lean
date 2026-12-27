import CombUnipotent.Analysis.OpenCellCompactChart

/-! # Smooth scalar bumps lifted through a possibly nonfree orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H : Type*} [Group G]
  [TopologicalSpace G]
  [T2Space G]
  {I X V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → X} {P : Bundle pr I V}

/-- The cutoff is defined on the base, hence need not separate sheets
of a central covering. -/
def scalarBump (P : Bundle pr I V) (i : I) (b : V → ℝ) (x : X) : ℝ :=
  if x ∈ P.U i then b (P.z i x) else 0

omit [FiniteDimensional ℝ V] in
theorem scalarBump_continuous (P : Bundle pr I V) (i : I) {b : V → ℝ}
    (hb : Continuous b) (hc : HasCompactSupport b) :
    Continuous (scalarBump P i b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ P.U i
  · have hh := (P.isOpen i).mem_nhds hx
    apply (hb.continuousAt.comp ((P.coord i).continuousAt hh)).congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    simp [scalarBump,hy]
  · have hk := (show IsCompact (tsupport b) from hc).image (P.projection i)
    have hn : x ∉ (pr ∘ P.lift i) '' tsupport b := by
      rintro ⟨y,_,rfl⟩
      exact hx (P.source _ _)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with y hy
    by_cases h : y ∈ P.U i
    · have h₀ : b (P.z i y) = 0 := by
        by_contra h'
        exact hy ⟨_,subset_tsupport _ h',P.target _ _ h⟩
      simp [scalarBump,h,h₀]
    · simp [scalarBump,h]

theorem LocalProper.bump {f : G → X} (h : LocalProper P f)
    (hf : Continuous f) (i : I) (hi : f 1 ∈ P.U i)
    {U : Set G} (hu : IsOpen U) (he : ∀ g, f g = f 1 → g ∈ U) :
    ∃ (b : V → ℝ) (w : G → ℝ), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      Continuous w ∧ HasCompactSupport w ∧ 0 ≤ w ∧ w 1 ≠ 0 ∧ Function.support w ⊆ U ∧
      ∀ g, w g = scalarBump P i b (f g) := by
  obtain ⟨r,hr,hs⟩ := h.shrink hf i hi hu he
  let x := P.z i (f 1)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let w := scalarBump P i b ∘ f
  have hw : Continuous w := (scalarBump_continuous _ _ b.continuous b.hasCompactSupport).comp hf
  refine ⟨b,w,b.contDiff,b.hasCompactSupport,hw,?_,?_,?_,?_,fun _ ↦ rfl⟩
  · have hc := h i _ (show IsCompact (tsupport b) from b.hasCompactSupport)
    apply hc.of_isClosed_subset (isClosed_tsupport w)
    apply closure_minimal _ hc.isClosed
    intro g hg
    change scalarBump P i b (f g) ≠ 0 at hg
    by_cases h' : f g ∈ P.U i
    · exact ⟨_,subset_tsupport _ (by simpa [scalarBump,h'] using hg :
        b (P.z i (f g)) ≠ 0),P.target _ _ h'⟩
    · simp [scalarBump,h'] at hg
  · intro g
    exact ite_nonneg b.nonneg le_rfl
  · have e := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [w,scalarBump,hi,show b (P.z i (f 1)) = 1 from e]
  · intro g hg
    change scalarBump P i b (f g) ≠ 0 at hg
    by_cases h' : f g ∈ P.U i
    · apply hs g h'
      by_contra! e
      exact hg (by simp [scalarBump,h',b.zero_of_le_dist e])
    · simp [scalarBump,h'] at hg
end Compact
end BMSZ.Analysis.OpenCell
