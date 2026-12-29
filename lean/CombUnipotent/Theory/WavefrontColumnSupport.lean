import CombUnipotent.Analysis.OpenCellCompactExtensionSmooth
import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # Support of translated test functions and of invariant derivatives -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f g : G → ℂ} {d : ℝ → G}

theorem compact_derivative (hs : HasCompactSupport f) (hd : Direction d)
    (h : ∀ x, HasDerivAt (fun t ↦ f (x*d t)) (g x) 0) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact hs.isCompact
  intro x hx
  by_contra hn
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  have ht : Tendsto (fun t ↦ x*d t) (𝓝 0) (𝓝 x) := by
    simpa only [Pi.mul_apply,hd.zero,mul_one] using!
      (continuous_const.mul hd.cont : Continuous (fun t ↦ x*d t)).tendsto 0
  exact hx ((h x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    (he.comp_tendsto ht)))

omit [IsTopologicalGroup G] in
theorem along (hd : Direction d)
    (h : ∀ x, HasDerivAt (fun t ↦ f (x*d t)) (g x) 0) (x : G) (s : ℝ) :
    HasDerivAt (fun t ↦ f (x*d t)) (g (x*d s)) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [hd.zero,hd.add,mul_one,zero_add,mul_assoc] using!
    (h (x*d s)).tendsto_slope_zero

theorem support_right {X E : Type} [TopologicalSpace X] [T2Space X] [Zero E]
    {a : X → G} (ha : IsProperMap a) (hs : HasCompactSupport f)
    (b : X → E) (x : G) [SMulWithZero ℂ E] :
    HasCompactSupport (fun z ↦ f (a z * x) • b z) := by
  have hp := (Homeomorph.mulRight x).isProperMap.comp ha
  apply HasCompactSupport.of_support_subset_isCompact (hp.isCompact_preimage hs.isCompact)
  intro z hz
  apply subset_tsupport f
  intro he
  exact hz (by change f (a z*x) • b z = 0; rw [show f (a z*x) = 0 from he,zero_smul])

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
