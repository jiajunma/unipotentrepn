import CombUnipotent.Analysis.TensorIntegral
import CombUnipotent.Analysis.TensorMap

/-!
# Pairings obtained by integrating a family of bilinear forms

Tensor the first space with the scalar line and then evaluate at
one in that line. The existing four-variable tensor integral theorem
supplies the extension and joint continuity.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis MeasureTheory

variable {E F V G : Type} [MeasurableSpace G] {μ : Measure G}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem test_integral (T : G → Pairing E F) (L : G → V →ₗ[ℂ] ℂ)
    {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ V}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    {m : G → ℝ} (hm : ∀ g, 0 ≤ m g) (hi : Integrable m μ)
    (hb : ∀ g x y v, ‖T g x y * L g v‖ ≤ m g * p x * (q y * r v))
    (ha : ∀ x y v, AEStronglyMeasurable (fun g ↦ T g x y * L g v) μ) :
    ∃ A : Pairing E (CompletedTensor F V),
      (Continuous fun z : E × CompletedTensor F V ↦ A z.1 z.2) ∧
      ∀ x y v, Integrable (fun g ↦ T g x y * L g v) μ ∧
        A x (pureTensor y v) = ∫ g, T g x y * L g v ∂μ := by
  let S (g) : Pairing ℂ V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (L g)
  let B (g) := tensorPair (T g) (S g)
  have he (g x c y v) :
      B g (Projective.elementary x c) (Projective.elementary y v) =
        c * (T g x y * L g v) := by
    change T g x y * (c * L g v) = _
    exact mul_left_comm _ _ _
  have h1 : Continuous (normSeminorm ℂ ℂ) := continuous_norm
  obtain ⟨R,A,hR,hA,h⟩ := tensor_integral B hp h1 hq hr hm hi (by
    intro g x c y v
    rw [he,norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb g x y v) (norm_nonneg c)).trans_eq ?_
    change _ = m g * (p x * ‖c‖) * _
    ring) (by
    intro x c y v
    simp only [he]
    exact (ha x y v).const_mul c)
  let e : E →ₗ[ℂ] CompletedTensor E ℂ := CompletedTensor.pure.flip 1
  have hc : Continuous e := continuous_pureTensor.comp (continuous_id.prodMk continuous_const)
  refine ⟨A.comp e,hA.comp ((hc.comp continuous_fst).prodMk continuous_snd),fun x y v ↦ ?_⟩
  have hh := h (e x) (pureTensor y v)
  have hf : (fun g ↦ R g (e x) (pureTensor y v)) = fun g ↦ T g x y * L g v := by
    funext g
    exact (hR g (Projective.elementary x 1) (Projective.elementary y v)).trans
      ((he g x 1 y v).trans (one_mul _))
  rw [hf] at hh
  exact ⟨hh.1,hh.2.2⟩

end BMSZ.Howe
