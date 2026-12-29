import CombUnipotent.Analysis.NativeDenseExtension
import CombUnipotent.Analysis.TensorQuotientMap

/-! # A controlled map on a dense tensor subspace -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open scoped NNReal

variable {E W T H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem extend_tensor (k : W →ₗ[ℂ] E) (hk : Function.Injective k) (hd : DenseRange k)
    (L : W →ₗ[ℂ] T →ₗ[ℂ] H) {p : Seminorm ℂ E} {q : Seminorm ℂ T}
    (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x y, ‖L x y‖ ≤ p (k x) * q y) :
    ∃ B : CompletedTensor E T →L[ℂ] H, ∀ x y, B (pureTensor (k x) y) = L x y := by
  have ex (y : T) : ∃ R : E →L[ℂ] H, (∀ x, R (k x) = L x y) ∧
      ∀ z, ‖R z‖ ≤ p z * q y := by
    let c : ℝ≥0 := ⟨q y, apply_nonneg _ _⟩
    obtain ⟨R,e,b⟩ := extend_dense k hk hd (L.flip y) (p := c • p)
      (continuous_const.mul hp) (fun x ↦ (h x y).trans_eq (mul_comm _ _))
    exact ⟨R,e,fun z ↦ (b z).trans_eq (mul_comm _ _)⟩
  choose R he hb using ex
  let B : E →ₗ[ℂ] T →ₗ[ℂ] H :=
    LinearMap.mk₂ ℂ (fun z y ↦ R y z)
      (fun _ _ y ↦ map_add (R y) _ _) (fun _ _ y ↦ map_smul (R y) _ _)
      (fun z y t ↦ by
        apply hd.induction_on (p := fun w ↦ R (y+t) w = R y w + R t w) z
          (isClosed_eq (R _).continuous ((R _).continuous.add (R _).continuous))
        intro w
        rw [he, he, he, map_add])
      (fun a z y ↦ by
        apply hd.induction_on (p := fun w ↦ R (a • y) w = a • R y w) z
          (isClosed_eq (R _).continuous ((R _).continuous.const_smul a))
        intro w
        rw [he, he, map_smul])
  let D : Projective E T →ₗ[ℂ] H := TensorProduct.lift B
  have hD : Continuous D := by
    apply controlled_continuous D (Projective.continuous_projective hp hq)
    exact Projective.le_gauge (s := (normSeminorm ℂ H).comp D) fun x y ↦ hb y x
  let A : Projective E T →L[ℂ] H := ⟨D,hD⟩
  exact ⟨A.fromCompletion, fun x y ↦
    (A.fromCompletion_apply_coe (Projective.elementary (k x) y)).trans (he y x)⟩

variable [TopologicalSpace W]

/-- No embedding theorem for the completed tensor map is required. -/
theorem extend_completed (k : W →L[ℂ] E) (hk : Function.Injective k) (hd : DenseRange k)
    (L : CompletedTensor W T →L[ℂ] H) {p : Seminorm ℂ E} {q : Seminorm ℂ T}
    (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x y, ‖L (pureTensor x y)‖ ≤ p (k x) * q y) :
    ∃ B : CompletedTensor E T →L[ℂ] H, ∀ x,
      B (CompletedTensor.map k (ContinuousLinearMap.id ℂ T) x) = L x := by
  let A := (CompletedTensor.pure (E := W) (F := T)).compr₂ L.toLinearMap
  obtain ⟨B,hB⟩ := extend_tensor k.toLinearMap hk hd A hp hq h
  have he : B.comp (CompletedTensor.map k (ContinuousLinearMap.id ℂ T)) = L := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply, CompletedTensor.map_pure]
    exact hB x y
  exact ⟨B, fun x ↦ DFunLike.congr_fun he x⟩

end BMSZ.Analysis.Positive.Matching
