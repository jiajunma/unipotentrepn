import CombUnipotent.Analysis.OpenCellCompactExhaustion

/-! # Building the test and ambient integrals from the same scalar bounds -/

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

variable {S₀ : G → Pairing F V}
  {r₀ : Seminorm ℂ (CompletedTensor E F)} {s₀ : Seminorm ℂ (CompletedTensor U V)}
  {c₀ : ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ U} {u : G → ℝ}

/-- The data can be read on the scalar compact picture and on the
coefficient of the first representation. -/
structure Data (dg : Measure G) (W : View dk S)
    (A : G → Pairing E U) (S₀ : G → Pairing F V)
    (a : F →L[ℂ] X) (b : V →L[ℂ] Y)
    (p : Seminorm ℂ E) (q : Seminorm ℂ U) (u : G → ℝ) : Prop where
  cp : Continuous p
  cq : Continuous q
  bound : CoeffBound A p q u
  nonneg : ∀ g, 0 ≤ u g
  integrable : Integrable (fun g ↦ u g * W.major g) dg
  meas : ∀ x f y v, AEStronglyMeasurable (fun g ↦ A g x y * S g f v) dg
  agrees : ∀ g f v, S g (a f) (b v) = S₀ g f v

namespace Data

variable {W : View dk S}
  (D : Data dg W A S₀ a b p q u)
include D

omit [OpensMeasurableSpace K] in
theorem integrals :
    (∃ r s c, Nonempty (MatrixIntegral dg A S r s c)) ∧
    (∃ r s c, Nonempty (MatrixIntegral dg A S₀ r s c)) := by
  let C := ∫ g, u g * W.major g ∂dg
  have h₀ (g) : 0 ≤ u g * W.major g :=
    mul_nonneg (D.nonneg g) (spherical_nonneg _ _)
  have hb (k : ℝ) (_ : 0 ≤ k) (f : G → ℂ) (hf : AEStronglyMeasurable f dg)
      (h : ∀ g, ‖f g‖ ≤ u g * W.major g * k) :
      Integrable f dg ∧ (∫ g, ‖f g‖ ∂dg) ≤ k * C := by
    have h₁ := D.integrable.mul_const k
    have h₂ := h₁.mono' hf (Eventually.of_forall h)
    refine ⟨h₂,(integral_mono h₂.norm h₁ h).trans_eq ?_⟩
    rw [integral_mul_const,mul_comm]
  have hS : CoeffBound S₀ (W.p.comp a.toLinearMap) (W.q.comp b.toLinearMap) W.major := by
    intro g f v
    rw [← D.agrees]
    exact W.bound g _ _
  have ha : Continuous W.p := W.left.continuous.norm
  have hb' : Continuous W.q := W.dual.continuous.norm
  exact ⟨⟨_,_,_,matrix_integral D.cp ha D.cq hb' D.bound W.bound h₀ D.meas hb⟩,
    ⟨_,_,_,matrix_integral (q := W.p.comp a.toLinearMap) (s := W.q.comp b.toLinearMap)
      (B := S₀) D.cp (ha.comp a.continuous) D.cq (hb'.comp b.continuous)
      D.bound hS h₀ (fun x f y v ↦ by simp_rw [← D.agrees]; exact D.meas _ _ _ _) hb⟩⟩

theorem tests (I : MatrixIntegral dg A S₀ r₀ s₀ c₀)
    (J : MatrixIntegral dg A S r s c)
    (hl : TestsOn dk a W.left) (hr : TestsOn dk b W.dual) :
    Tests I.form J.form
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a).toLinearMap
      (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b).toLinearMap :=
  W.test_kernel J D.bound D.nonneg D.integrable I D.cp D.cq hl hr D.agrees

end Data

end Compact
end BMSZ.Analysis.OpenCell
