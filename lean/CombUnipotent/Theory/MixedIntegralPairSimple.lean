import CombUnipotent.Theory.MixedIntegralUnique

/-! # Compact scalar sections with values in the residual Hilbert space -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral
open MeasureTheory Analysis InducedUnitary
open scoped Classical ComplexConjugate InnerProductSpace

namespace CompactPair
variable {G H K : Type} [Group G] [Group H]
    {X : Action G} {Y : Action H}
    [TopologicalSpace K] [CompactSpace K]
    (s : X.V →L[ℂ] C(K,ℂ)) (D : Metric Y)

def simple : X.V →ₗ[ℂ] Y.V →ₗ[ℂ] C(K,D.hilbert.E) :=
  LinearMap.mk₂ ℂ (fun x y ↦
    (⟨fun k ↦ s x k • D.hilbert.embed y,(s x).continuous.smul continuous_const⟩ :
      C(K,D.hilbert.E)))
    (by intros; ext; simp [add_smul])
    (by intros; ext; simp [mul_smul])
    (by intros; ext; simp [smul_add])
    (by intros; ext; simp; exact smul_comm ..)

def elementary : Projective X.V Y.V →ₗ[ℂ] C(K,D.hilbert.E) :=
  TensorProduct.lift (simple s D)

omit [CompactSpace K] in
theorem elementary_apply (x : X.V) (y : Y.V) (k : K) :
    elementary s D (Projective.elementary x y) k = s x k • D.hilbert.embed y := rfl

theorem elementary_norm (x : X.V) (y : Y.V) :
    ‖elementary s D (Projective.elementary x y)‖ ≤ ‖s x‖ * ‖D.hilbert.embed y‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro k
  rw [elementary_apply,norm_smul]
  exact mul_le_mul_of_nonneg_right ((s x).norm_coe_le_norm k) (norm_nonneg _)

end CompactPair
end BMSZ.Theory.MixedIntegral
