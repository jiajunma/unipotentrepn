import CombUnipotent.Analysis.OpenCellCompactView

/-! # Uniform estimates and limits on elementary tensor coefficients -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K G E U F V X Y : Type*}
  [MeasurableSpace G] [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K]
  {dk : Measure K} {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {a : F →L[ℂ] X} {b : V →L[ℂ] Y}
  {A : G → Pairing E U} {S : G → Pairing X Y}
  {r : Seminorm ℂ (CompletedTensor E X)} {s : Seminorm ℂ (CompletedTensor U Y)}
  {c : ℝ}

namespace View

variable (W : View dk S) (J : MatrixIntegral dg A S r s c)
  {p : Seminorm ℂ E} {q : Seminorm ℂ U} {u : G → ℝ}
  (h : CoeffBound A p q u) (hu : ∀ g, 0 ≤ u g)
  (hi : Integrable (fun g ↦ u g * W.major g) dg)

include J h hu hi in
theorem pair {f : ℕ → X} {v : ℕ → Y} {x : X} {y : Y}
    (hl : Approximates dk (fun n ↦ W.left (f n)) (W.left x))
    (hr : Approximates dk (fun n ↦ W.dual (v n)) (W.dual y)) (e : E) (d : U) :
    (∀ n, ‖J.form (pureTensor e (f n)) (pureTensor d (v n))‖ ≤
      (∫ g, u g * W.major g ∂dg) * (p e * W.p x) * (q d * W.q y)) ∧
    Tendsto (fun n ↦ J.form (pureTensor e (f n)) (pureTensor d (v n))) atTop
      (𝓝 (J.form (pureTensor e x) (pureTensor d y))) := by
  simp only [J.formula]
  let m (g : G) := (u g * W.major g) * (p e * W.p x) * (q d * W.q y)
  have hm : Integrable m dg := (hi.mul_const _).mul_const _
  have hb (n g) : ‖A g e d * S g (f n) (v n)‖ ≤ m g := by
    have hgn : 0 ≤ u g * W.major g :=
      mul_nonneg (hu g) (spherical_nonneg _ _)
    apply (h.mul W.bound g e (f n) d (v n)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hl.1 n) (apply_nonneg p _)) hgn)
      (mul_le_mul_of_nonneg_left (hr.1 n) (apply_nonneg q _))
      (mul_nonneg (apply_nonneg q _) (apply_nonneg W.q _))
      (mul_nonneg hgn (mul_nonneg (apply_nonneg p _) (apply_nonneg W.p _)))
  constructor
  · intro n
    apply (norm_integral_le_of_norm_le hm (Eventually.of_forall (hb n))).trans_eq
    simp only [m, integral_mul_const]
  · refine tendsto_integral_of_dominated_convergence m ?_ hm
      (fun n ↦ Eventually.of_forall (hb n)) (Eventually.of_forall fun g ↦
        tendsto_const_nhds.mul (W.limit hl hr g))
    intro n
    simpa only [J.pure] using
      (J.absolute (pureTensor e (f n)) (pureTensor d (v n))).aestronglyMeasurable

end View

end Compact
end BMSZ.Analysis.OpenCell
