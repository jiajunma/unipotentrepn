import CombUnipotent.Howe.ScaleWindow
import CombUnipotent.Howe.OrbitControl

/-!
# Schwartz smoothing with a fixed compact window

The chart is evaluated at the scaled argument. A cutoff in this same
argument controls translates uniformly for all scales, including zero.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact Analysis.OpenCell.Frechet
open Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}

namespace Window

variable (a : Window c)

omit [IsTopologicalGroup G] in
theorem continuous_bound (b : Box n → ℝ) (hb : Continuous b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖a.f x‖ * b x ≤ C := by
  obtain ⟨C, hC⟩ := ((show IsCompact (tsupport a.f) from a.compact).image (a.smooth.continuous.norm.mul hb)).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport a.f
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul]
  exact le_max_right _ _

variable [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : G →* (E →L[ℂ] E)} (hs : ∀ x, Continuous fun g ↦ π g x)

include hs in
theorem summable (r : ℝ) (φ : 𝓢(Box n, ℂ)) (v : E) :
    SummableIn volume (fun x ↦ a.density r φ x • π (c.word (r • x)) v) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace _
  have hw : Continuous c.word := MatrixBox.cont c.d (fun j ↦ c.dir (axis j))
  have hv : Continuous fun x ↦ π (c.word x) v := (hs v).comp hw
  apply SummableIn.of_bound ((a.density_cont r φ).smul
    (hv.comp (show Continuous (fun x : Box n ↦ r • x) by fun_prop))).stronglyMeasurable
  intro p hp
  obtain ⟨C, _, hC⟩ := a.continuous_bound _ (hp.comp hv)
  refine ⟨_, (φ.integrable (μ := volume)).norm.const_mul C, fun x ↦ ?_⟩
  change p (a.density r φ x • π (c.word (r • x)) v) ≤ C * ‖φ x‖
  rw [map_smul_eq_mul, density, norm_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

variable [CompleteSpace E]

def smear (r : ℝ) (φ : 𝓢(Box n, ℂ)) (v : E) : E := (a.summable hs r φ v).integral

theorem applied (r : ℝ) (φ : 𝓢(Box n, ℂ)) (v : E) (L : E →L[ℂ] ℂ) :
    Integrable (fun x ↦ a.density r φ x * L (π (c.word (r • x)) v)) ∧
      L (a.smear hs r φ v) = ∫ x, a.density r φ x * L (π (c.word (r • x)) v) := by
  simpa only [smear, map_smul, smul_eq_mul] using (a.summable hs r φ v).represents L

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] in
theorem cost_bound (q : Controlled π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖a.f x‖ * q.cost (c.word x) ≤ C :=
  a.continuous_bound _ (q.continuous.comp (MatrixBox.cont c.d (fun j ↦ c.dir (axis j))))

theorem smear_bound (q : Controlled π) {C : ℝ}
    (hC : ∀ x, ‖a.f x‖ * q.cost (c.word x) ≤ C)
    (r : ℝ) (φ : 𝓢(Box n, ℂ)) (v : E) :
    q.p (a.smear hs r φ v) ≤ C * (∫ x, ‖φ x‖) * q.p v := by
  obtain ⟨L, hL, he⟩ := norming q.cont (a.smear hs r φ v)
  rw [← he, (a.applied hs r φ v L).2, ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((φ.integrable (μ := volume)).norm.const_mul C).mul_const (q.p v))
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, density, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((hL _).trans (q.bound _ _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [← mul_assoc, mul_right_comm ‖a.f _‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) (apply_nonneg _ _)

end Window
end BMSZ.Howe.Scale
