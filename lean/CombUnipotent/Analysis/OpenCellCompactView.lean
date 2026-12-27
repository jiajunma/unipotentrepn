import CombUnipotent.Analysis.OpenCellCompactTests

/-! # Scalar restrictions to the compact picture in (7.14) -/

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

/-- Only the scalar compact picture is needed, with no vector-valued
identification for full or open-cell tensor products. -/
structure View (dk : Measure K) (S : G → Pairing X Y) where
  action : G → Change dk
  ρ : G → K → ℂ
  int : ∀ g, Integrable (ρ g) dk
  left : X →L[ℂ] C(K,ℂ)
  dual : Y →L[ℂ] C(K,ℂ)
  formula : ∀ g x y, S g x y = pairing dk
    (translate (ρ g) (action g).move (left x)) (dual y)

def Approximates (dk : Measure K) (f : ℕ → C(K,ℂ)) (x : C(K,ℂ)) : Prop :=
  (∀ n, ‖f n‖ ≤ ‖x‖) ∧ ∀ᵐ k ∂dk, Tendsto (fun n ↦ f n k) atTop (𝓝 (x k))

def TestsOn (dk : Measure K) (a : F →L[ℂ] X) (l : X →L[ℂ] C(K,ℂ)) : Prop :=
  ∀ x, ∃ f : ℕ → F, Approximates dk (fun n ↦ l (a (f n))) (l x)

omit [OpensMeasurableSpace K] in
theorem Approximates.const (dk : Measure K) (x : C(K,ℂ)) :
    Approximates dk (fun _ ↦ x) x :=
  ⟨fun _ ↦ le_rfl,Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

namespace View
variable (W : View dk S)

def major (g : G) := spherical dk (W.ρ g)
def p := (normSeminorm ℂ C(K,ℂ)).comp W.left.toLinearMap
def q := (normSeminorm ℂ C(K,ℂ)).comp W.dual.toLinearMap

omit [MeasurableSpace G] [OpensMeasurableSpace K] in
theorem bound : CoeffBound S W.p W.q W.major := by
  intro g x y
  rw [W.formula]
  exact (compact_sup_bound _ (W.int g) _ _).trans_eq
    (show W.major g * W.p x * W.q y = W.p x * W.q y * W.major g by ring)

omit [MeasurableSpace G] in
theorem limit {f : ℕ → X} {v : ℕ → Y} {x : X} {y : Y}
    (hl : Approximates dk (fun n ↦ W.left (f n)) (W.left x))
    (hr : Approximates dk (fun n ↦ W.dual (v n)) (W.dual y)) (g : G) :
    Tendsto (fun n ↦ S g (f n) (v n)) atTop (𝓝 (S g x y)) := by
  simp only [W.formula,pairing,translate]
  apply tendsto_integral_of_dominated_convergence
    (fun k ↦ ‖W.ρ g k‖ * ‖W.left x‖ * ‖W.dual y‖)
  · intro n
    exact ((W.int g).aestronglyMeasurable.mul
      (((W.left (f n)).continuous.measurable.comp
        (W.action g).meas).aestronglyMeasurable)).mul
      (W.dual (v n)).continuous.aestronglyMeasurable
  · exact ((W.int g).norm.mul_const _).mul_const _
  · intro n
    filter_upwards with k
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (((W.left (f n)).norm_coe_le_norm _).trans (hl.1 n)) (norm_nonneg _))
      (((W.dual (v n)).norm_coe_le_norm _).trans (hr.1 n))
      (norm_nonneg _) (by positivity)
  · filter_upwards [(W.action g).quasi.ae hl.2,hr.2] with k ha hb
    exact (tendsto_const_nhds.mul ha).mul hb

end View

end Compact
end BMSZ.Analysis.OpenCell
