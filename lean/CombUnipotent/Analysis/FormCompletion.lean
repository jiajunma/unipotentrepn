import CombUnipotent.Analysis.TensorGauge
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Extension of coefficient pairings by completion

A bilinear form need not be uniformly continuous on a product. We extend
the two linear maps in succession, retaining a common seminorm estimate.
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace Filter Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Bilinear pairing before or after integration. -/
abbrev Pairing (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] :=
  E →ₗ[ℂ] F →ₗ[ℂ] ℂ

/-- Joint continuity from a product estimate on arbitrary topological modules. -/
theorem pairing_continuous [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (B : Pairing E F) {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) {C : ℝ}
    (h : ∀ x y, ‖B x y‖ ≤ C * p x * q y) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let f := fun w : E × F ↦ C * p (w.1 - z.1) * q w.2 + C * p z.1 * q (w.2 - z.2)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := f) ?_ ?_
  · intro w
    have e : B w.1 w.2 - B z.1 z.2 = B (w.1 - z.1) w.2 + B z.1 (w.2 - z.2) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
  · have hf : Continuous f :=
      ((continuous_const.mul (hp.comp (continuous_fst.sub continuous_const))).mul
        (hq.comp continuous_snd)).add
          (continuous_const.mul (hq.comp (continuous_snd.sub continuous_const)))
    have hz : f z = 0 := by simp [f]
    exact hz ▸ hf.tendsto z

section Complete

variable [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
  {p : Seminorm ℂ E} (hp : Continuous p)

/-- Extend the seminorm along the canonical dense map. -/
def completedGauge : Seminorm ℂ (Completion E) :=
  let h := Seminorm.uniformContinuous_of_continuousAt_zero (p := p) hp.continuousAt
  let hc : Continuous (Completion.extension p) := Completion.continuous_extension
  Seminorm.ofSMulLE (𝕜 := ℂ) (Completion.extension p)
    (by simpa using (Completion.extension_coe h (0 : E)))
    (fun x y ↦ by
      refine Completion.induction_on₂ x y (isClosed_le (hc.comp continuous_add)
        ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_
      intro a b
      rw [← Completion.coe_add, Completion.extension_coe h, Completion.extension_coe h,
        Completion.extension_coe h]
      exact map_add_le_add _ _ _)
    (fun c x ↦ by
      refine Completion.induction_on x (isClosed_le (hc.comp (continuous_const_smul c))
        (continuous_const.mul hc)) ?_
      intro a
      rw [← Completion.coe_smul, Completion.extension_coe h, Completion.extension_coe h,
        map_smul_eq_mul])

@[simp] theorem completedGauge_coe (x : E) : completedGauge hp (x : Completion E) = p x :=
  Completion.extension_coe (Seminorm.uniformContinuous_of_continuousAt_zero hp.continuousAt) x

theorem continuous_completedGauge : Continuous (completedGauge hp) :=
  Completion.continuous_extension

end Complete

section Right
variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  [UniformSpace F] [IsUniformAddGroup F] [UniformContinuousConstSMul ℂ F]
  (B : Pairing E F) {p : Seminorm ℂ E} {q : Seminorm ℂ F}
  (hp : Continuous p) (hq : Continuous q) {C : ℝ}
  (h : ∀ x y, ‖B x y‖ ≤ C * p x * q y)

include hp hq h in
theorem extend_right :
    ∃ A : Pairing E (Completion F),
      (∀ x (y : F), A x y = B x y) ∧
      ∀ x y, ‖A x y‖ ≤ C * p x * completedGauge hq y := by
  let L := fun x : E ↦ (⟨B x, (pairing_continuous B hp hq h).comp
    (continuous_const.prodMk continuous_id)⟩ : F →L[ℂ] ℂ).fromCompletion
  have he (x : E) (y : F) : L x y = B x y :=
    ContinuousLinearMap.fromCompletion_apply_coe _ _
  let A : Pairing E (Completion F) := LinearMap.mk₂ ℂ (fun x y ↦ L x y)
    (fun a b y ↦ by
      refine Completion.induction_on y (isClosed_eq (L (a + b)).continuous
        ((L a).continuous.add (L b).continuous)) ?_
      intro v
      rw [he, he, he, map_add, LinearMap.add_apply])
    (fun c a y ↦ by
      refine Completion.induction_on y (isClosed_eq (L (c • a)).continuous
        ((continuous_const_smul c).comp (L a).continuous)) ?_
      intro v
      rw [he, he, map_smul, LinearMap.smul_apply])
    (fun a _ _ ↦ map_add (L a) _ _) (fun _ a _ ↦ map_smul (L a) _ _)
  refine ⟨A, he, fun x y ↦ ?_⟩
  change ‖L x y‖ ≤ _
  refine Completion.induction_on y (isClosed_le (L x).continuous.norm
    (continuous_const.mul (continuous_completedGauge hq))) ?_
  intro b
  rw [he, completedGauge_coe]
  exact h _ _

end Right

/-- Extension to both completions, with the same constant. -/
theorem extend_pairing [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
    [UniformSpace F] [IsUniformAddGroup F] [UniformContinuousConstSMul ℂ F]
    (B : Pairing E F) {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) {C : ℝ}
    (h : ∀ x y, ‖B x y‖ ≤ C * p x * q y) :
    ∃ A : Pairing (Completion E) (Completion F),
      (∀ (x : E) (y : F), A x y = B x y) ∧
      (∀ x y, ‖A x y‖ ≤ C * completedGauge hp x * completedGauge hq y) ∧
      Continuous fun z : Completion E × Completion F ↦ A z.1 z.2 := by
  obtain ⟨L, he, hl⟩ := extend_right B hp hq h
  obtain ⟨R, hr, hb⟩ := extend_right L.flip (continuous_completedGauge hq) hp (C := C)
    (fun y x ↦ (hl x y).trans_eq (mul_right_comm _ _ _))
  have hb' (x y) : ‖R.flip x y‖ ≤ C * completedGauge hp x * completedGauge hq y :=
    (hb y x).trans_eq (mul_right_comm _ _ _)
  exact ⟨R.flip, fun x y ↦ (hr _ _).trans (he x y), hb',
    pairing_continuous _ (continuous_completedGauge hp) (continuous_completedGauge hq) hb'⟩

end BMSZ.Analysis
