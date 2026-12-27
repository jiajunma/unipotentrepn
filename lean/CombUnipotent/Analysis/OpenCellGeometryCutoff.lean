import CombUnipotent.Analysis.OpenCellGeometryProper

/-! # A smooth compactly supported profile with constant orbital integral -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology ContDiff

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
  {a : G → Y → Y} {t : G → ℝ}

/-- The evaluation space in this definition is the quotient by the stabilizer.
The compact slice need not meet an orbit in a unique point. -/
structure Slice (a : G → Y → Y) (t : G → ℝ) (X : Type*) [TopologicalSpace X] where
  base : X → Y
  mul : ∀ g h y, a h (a g y) = a (g*h) y
  quotient : IsQuotientMap (fun z : G × X ↦ a z.1 (base z.2))
  agree : ∀ g h x y, a g (base x) = a h (base y) → t g = t h

namespace Slice
variable (S : Slice a t X)

omit [T2Space G] [T2Space Y] [CompactSpace X] in
theorem descend (ht : Continuous t) :
    ∃ d : Y → ℝ, Continuous d ∧ ∀ g x, d (a g (S.base x)) = t g := by
  choose u hu using S.quotient.surjective
  let d (y) := t (u y).1
  have h (g x) : d (a g (S.base x)) = t g := S.agree _ g _ x (hu _)
  refine ⟨d,S.quotient.continuous_iff.mpr ?_,h⟩
  exact (ht.comp continuous_fst).congr (fun z ↦ (h z.1 z.2).symm)

include S in
omit [T2Space G] [T2Space Y] in
theorem proper_descend (ht : IsProperMap t) :
    ∃ d : Y → ℝ, IsProperMap d ∧ ∀ g x, d (a g (S.base x)) = t g := by
  obtain ⟨d,hd,hu⟩ := S.descend ht.continuous
  refine ⟨d,isProperMap_iff_isCompact_preimage.mpr ⟨hd,fun s hs ↦ ?_⟩,hu⟩
  have h := ((ht.isCompact_preimage hs).prod isCompact_univ).image S.quotient.continuous
  apply h.of_isClosed_subset (hs.isClosed.preimage hd)
  intro y hy
  obtain ⟨⟨g,x⟩,rfl⟩ := S.quotient.surjective y
  refine ⟨(g,x),⟨?_,Set.mem_univ _⟩,rfl⟩
  change t g ∈ s
  rw [← hu g x]
  exact hy

variable [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]

/-- A single smooth function on the line, pulled back by the descended
radius, serves on all fibers. There is no variable denominator. -/
theorem profile (ht : IsProperMap t) :
    ∃ (d : Y → ℝ) (b : ℝ → ℝ), IsProperMap d ∧ (∀ g x, d (a g (S.base x)) = t g) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ u, 0 ≤ b u) ∧
      HasCompactSupport (b ∘ d) ∧
      ∀ y, Integrable (fun g ↦ b (d (a g y))) μ ∧ (∫ g, b (d (a g y)) ∂μ) = 1 := by
  obtain ⟨d,hd,he⟩ := S.proper_descend ht
  let f : ContDiffBump (t 1) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : Continuous (fun g ↦ f (t g)) := f.continuous.comp ht.continuous
  have hs : HasCompactSupport (fun g ↦ f (t g)) :=
    HasCompactSupport.of_support_subset_isCompact (ht.isCompact_preimage f.hasCompactSupport)
      (fun _ hz ↦ subset_tsupport f hz)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) hs
  let c := ∫ g, f (t g) ∂μ
  have hp : 0 < c := integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc hi
    (fun _ ↦ f.nonneg) (by rw [f.one_of_mem_closedBall
      (Metric.mem_closedBall_self f.rIn_pos.le)]; exact one_ne_zero)
  let b (u : ℝ) := f u / c
  have hb : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun u hu ↦
      subset_tsupport f (fun h ↦ hu (by simp [b,h]))
  refine ⟨d,b,hd,he,(f.contDiff (n := ⊤)).div_const c,hb,fun _ ↦ div_nonneg f.nonneg hp.le,
    HasCompactSupport.of_support_subset_isCompact (hd.isCompact_preimage hb)
      (fun _ hz ↦ subset_tsupport b hz),fun y ↦ ?_⟩
  obtain ⟨⟨g,x⟩,rfl⟩ := S.quotient.surjective y
  simp only [S.mul,he]
  refine ⟨(hi.div_const c).comp_mul_left g,?_⟩
  rw [integral_mul_left_eq_self (μ := μ) (fun k ↦ b (t k))]
  unfold b
  rw [integral_div]
  exact div_self hp.ne'

end Slice
end BMSZ.Analysis.OpenCell.Induction
