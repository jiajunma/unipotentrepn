import CombUnipotent.Analysis.OpenCellInductionFixed

/-!
# Normalizing a compactly supported cutoff along the fibers

The map a g y stands for g⁻¹ y. Its reversal of multiplication makes
the normalizing denominator constant on each orbit by left invariance.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory

variable {G Y : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {a : G → Y → Y} {b : Y → ℝ}

def volumeAt (μ : Measure G) (a : G → Y → Y) (b : Y → ℝ) (y : Y) : ℝ :=
  ∫ g, b (a g y) ∂μ

def cutoff (μ : Measure G) (a : G → Y → Y) (b : Y → ℝ) (y : Y) : ℝ :=
  b y / volumeAt μ a b y

omit [Group G] in
theorem cutoff_support [TopologicalSpace Y] [T2Space Y] (hb : HasCompactSupport b) :
    HasCompactSupport (cutoff μ a b) := by
  apply HasCompactSupport.of_support_subset_isCompact hb
  intro y hy
  apply subset_tsupport
  exact fun hz ↦ hy (by simp [cutoff,show b y = 0 from hz])

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

theorem volume_invariant (ha : ∀ g k y, a k (a g y) = a (g*k) y) (g : G) (y : Y) :
    volumeAt μ a b (a g y) = volumeAt μ a b y := by
  simp only [volumeAt,ha]
  exact integral_mul_left_eq_self (μ := μ) (fun k ↦ b (a k y)) g

theorem cutoff_normalized (ha : ∀ g k y, a k (a g y) = a (g*k) y)
    (hp : ∀ y, 0 < volumeAt μ a b y) (y : Y) :
    (∫ g, cutoff μ a b (a g y) ∂μ) = 1 := by
  simp only [cutoff,volume_invariant ha]
  rw [integral_div]
  exact div_self (hp y).ne'

variable [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G]
  [IsFiniteMeasureOnCompacts μ] [TopologicalSpace Y]

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem fiber_integrable (ha : ∀ y, IsProperMap (fun g ↦ a g y))
    (hb : Continuous b) (hs : HasCompactSupport b) (y : Y) :
    Integrable (fun g ↦ b (a g y)) μ := by
  apply (hb.comp (ha y).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact ((ha y).isCompact_preimage hs)
  exact fun g hg ↦ subset_tsupport b hg

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem volume_pos [μ.IsOpenPosMeasure] (ha : ∀ y, IsProperMap (fun g ↦ a g y))
    (hb : Continuous b) (hs : HasCompactSupport b) (hn : ∀ y, 0 ≤ b y)
    (hp : ∀ y, ∃ g, 0 < b (a g y)) (y : Y) : 0 < volumeAt μ a b y := by
  obtain ⟨g,hg⟩ := hp y
  exact integral_pos_of_integrable_nonneg_ne_zero (x := g)
    (hb.comp (ha y).continuous) (fiber_integrable ha hb hs y) (fun _ ↦ hn _) hg.ne'

/-- A compactly supported nonnegative test meeting every orbit produces
a compactly supported cutoff of integral one on all fibers. -/
theorem normalize [μ.IsOpenPosMeasure] [T2Space Y]
    (hm : ∀ g k y, a k (a g y) = a (g*k) y)
    (ha : ∀ y, IsProperMap (fun g ↦ a g y))
    (hb : Continuous b) (hs : HasCompactSupport b) (hn : ∀ y, 0 ≤ b y)
    (hp : ∀ y, ∃ g, 0 < b (a g y)) :
    HasCompactSupport (cutoff μ a b) ∧
    ∀ y, Integrable (fun g ↦ cutoff μ a b (a g y)) μ ∧
      (∫ g, cutoff μ a b (a g y) ∂μ) = 1 := by
  refine ⟨cutoff_support hs,fun y ↦ ⟨?_,cutoff_normalized hm (volume_pos ha hb hs hn hp) y⟩⟩
  simp only [cutoff,volume_invariant hm]
  exact (fiber_integrable ha hb hs y).div_const _

end BMSZ.Analysis.OpenCell.Induction
