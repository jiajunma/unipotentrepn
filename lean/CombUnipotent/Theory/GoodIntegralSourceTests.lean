import CombUnipotent.Theory.GoodIntegralSourceOperator

/-! # Testing smooth functions with all bounded linear functionals at once -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Operator

variable {X K Λ : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Λ] [DiscreteTopology Λ]

theorem restrict_unit {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (l : Λ → A) (hl : ∀ i, ‖l i‖ ≤ 1) :
    ∃ T : (A →L[ℝ] B) →L[ℝ] Λ →ᵇ B, ∀ f i, T f i = f (l i) := by
  have hb (f : A →L[ℝ] B) (i) : ‖f (l i)‖ ≤ ‖f‖ :=
    (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hl i))
  let S : (A →L[ℝ] B) →ₗ[ℝ] Λ →ᵇ B := {
    toFun := fun f ↦ ofNormedAddCommGroup _ continuous_of_discreteTopology _ (hb f)
    map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl }
  have hn (f) : ‖S f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (hb f)
  exact ⟨S.mkContinuous _ hn,fun _ _ ↦ rfl⟩

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- The test space is Banach even when its underlying domain has only
a seminorm and need not be complete. -/
private abbrev dualNormed : NormedAddCommGroup (E →L[ℂ] ℂ) :=
  NormedAddCommGroup.ofSeparation fun f h ↦ by
    ext x
    have hb := f.le_opNorm x
    rw [h,zero_mul] at hb
    exact norm_le_zero_iff.mp hb

attribute [local instance] dualNormed

theorem dual_operator (u : K → E) (v : (E →L[ℂ] ℂ) → C(K,ℂ))
    (hv : ∀ l k, v l k = l (u k)) :
    ∃ T : (E →L[ℂ] ℂ) →L[ℝ] C(K,ℂ), ∀ l, T l = v l := by
  let F (k : K) : (E →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (u k)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := F) fun l ↦
    ⟨‖v l‖,fun k ↦ by
      change ‖l (u k)‖ ≤ _
      rw [← hv]
      exact (v l).norm_coe_le_norm k⟩
  let T : (E →L[ℂ] ℂ) →ₗ[ℝ] C(K,ℂ) := {
    toFun := v
    map_add' := fun a b ↦ ContinuousMap.ext fun k ↦ by
      change v (a+b) k = v a k + v b k
      rw [hv,hv,hv]
      rfl
    map_smul' := fun c a ↦ ContinuousMap.ext fun k ↦ by
      change v (c • a) k = c • v a k
      rw [hv,hv]
      rfl }
  have hn (a) : ‖T a‖ ≤ max C 0 * ‖a‖ := by
    apply ((T a).norm_le (by positivity)).mpr
    intro k
    change ‖v a k‖ ≤ _
    rw [hv]
    exact ((F k).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left _ _)) (norm_nonneg _))
  exact ⟨T.mkContinuous _ hn,fun _ ↦ rfl⟩

theorem uniform_dual (u : X → K → E) (l : Λ → E →L[ℂ] ℂ) (hl : ∀ i, ‖l i‖ ≤ 1)
    (h : ∀ a : E →L[ℂ] ℂ, ∃ v : X → C(K,ℂ),
      ContDiff ℝ ∞ v ∧ ∀ x k, v x k = a (u x k)) :
    ∃ v : X → Λ →ᵇ C(K,ℂ), ContDiff ℝ ∞ v ∧ ∀ x i k, v x i k = l i (u x k) := by
  choose v hv he using h
  choose T hT using fun x ↦ dual_operator (u x) (fun a ↦ v a x) (fun a k ↦ he a x k)
  have ht : ContDiff ℝ ∞ T := by
    apply smooth
    intro a
    simp only [hT]
    exact hv a
  obtain ⟨R,hR⟩ := restrict_unit (B := C(K,ℂ)) l hl
  refine ⟨R ∘ T,?_,fun x i k ↦ ?_⟩
  · have hr : ContDiff ℝ ∞ R := by apply ContinuousLinearMap.contDiff
    exact hr.comp ht
  · rw [Function.comp_apply,hR,hT,he]

end Directional.Operator

end BMSZ.Theory.GoodIntegral
