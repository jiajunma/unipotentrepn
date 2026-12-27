import CombUnipotent.Analysis.OpenCellCompactPair

/-! # Two-sided kernel comparison from scalar restrictions alone -/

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
theorem both (hp : Continuous p) (hq : Continuous q)
    (hl : TestsOn dk a W.left) (hr : TestsOn dk b W.dual) :
    Approximate J.form b ∧ Approximate J.form.flip a := by
  let C := ∫ g, u g * W.major g ∂dg
  have hc : 0 ≤ C := integral_nonneg fun g ↦ mul_nonneg (hu g) (spherical_nonneg _ _)
  constructor
  · refine ⟨p,W.p,hp,W.left.continuous.norm,fun d y ↦ ?_⟩
    obtain ⟨v,hv⟩ := hr y
    have H (e : E) (x : X) := W.pair J h hu hi
      (f := fun _ ↦ x) (v := fun n ↦ b (v n)) (Approximates.const dk _) hv e d
    refine ⟨v,C * (q d * W.q y),mul_nonneg hc
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)),?_,fun e x ↦ (H e x).2⟩
    intro n e x
    exact ((H e x).1 n).trans_eq (by unfold C; ring)
  · refine ⟨q,W.q,hq,W.dual.continuous.norm,fun e x ↦ ?_⟩
    obtain ⟨f,hf⟩ := hl x
    have H (d : U) (y : Y) := W.pair J h hu hi
      (f := fun n ↦ a (f n)) (v := fun _ ↦ y) hf (Approximates.const dk _) e d
    refine ⟨f,C * (p e * W.p x),mul_nonneg hc
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)),?_,fun d y ↦ (H d y).2⟩
    intro n d y
    exact ((H d y).1 n).trans_eq (by unfold C; ring)

variable {S₀ : G → Pairing F V}
  {r₀ : Seminorm ℂ (CompletedTensor E F)} {s₀ : Seminorm ℂ (CompletedTensor U V)}
  {c₀ : ℝ} (I : MatrixIntegral dg A S₀ r₀ s₀ c₀)

include I J h hu hi in
theorem test_kernel (hp : Continuous p) (hq : Continuous q)
    (hl : TestsOn dk a W.left) (hr : TestsOn dk b W.dual)
    (he : ∀ g x y, S g (a x) (b y) = S₀ g x y) :
    Tests I.form J.form
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a).toLinearMap
      (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b).toLinearMap := by
  obtain ⟨h₁,h₂⟩ := W.both J h hu hi hp hq hl hr
  apply tests h₁ h₂ J.continuous_form I.continuous_form
  intro x f y v
  simp only [J.formula,I.formula,he]

end View

end Compact
end BMSZ.Analysis.OpenCell
