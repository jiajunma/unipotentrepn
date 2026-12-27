import CombUnipotent.Analysis.QuotientDualReproduce

/-! # Finite multiplicities imply finite rank of compact convolution -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K] {H : Type*} [Group H]
  {V U : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  (i : K →* H) (π : H →* (V →L[ℂ] V))

/-- Intertwiners from a finite space of continuous functions with right translation. -/
def homSpace (S : Submodule ℂ (K → ℂ)) : Submodule ℂ (S →ₗ[ℂ] V) where
  carrier := {T | ∀ t (f g : S), (∀ k, g.val k = f.val (k*t)) → T g = π (i t) (T f)}
  zero_mem' := by intros t f g h; simp
  add_mem' := by
    intro T R hT hR t f g h
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hT t f g h,hR t f g h]
  smul_mem' := by
    intro c T hT t f g h
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hT t f g h]

/-- It suffices to have finite multiplicities for the finite-dimensional
subrepresentations of the right regular representation of K. -/
def FiniteMultiplicity : Prop :=
  ∀ S : Submodule ℂ (K → ℂ), FiniteDimensional ℂ S →
    (∀ f ∈ S, Continuous f) → (∀ t f, f ∈ S → (fun k ↦ f (k*t)) ∈ S) →
    FiniteDimensional ℂ (homSpace i π S)

variable [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  {σ : H → U →L[ℂ] U} {B : Pairing V U}

theorem finite_rank_of_separation
    (ext : ∀ {y z : V}, (∀ L : V →L[ℂ] ℂ, L y = L z) → y = z)
    (hm : FiniteMultiplicity i π)
    (hc : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) π {f | Continuous f}) :
    Admissible dk i π := by
  intro κ hκ hf
  let S := Submodule.span ℂ (Set.range fun a : K ↦ fun k ↦ κ (k*a))
  have hs : FiniteDimensional ℂ S := hf
  have hsc (f) (h : f ∈ S) : Continuous f := by
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      exact hκ.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h₁ => exact continuous_const.smul h₁
  have hst (t f) (h : f ∈ S) : (fun k ↦ f (k*t)) ∈ S := by
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      exact Submodule.subset_span ⟨t*a,funext fun k ↦ congrArg κ (mul_assoc k t a).symm⟩
    | zero => exact S.zero_mem
    | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
    | smul a _ _ h₁ => exact S.smul_mem a h₁
  have : FiniteDimensional ℂ (homSpace i π S) := hm S hs hsc hst
  let f₀ : S := ⟨κ,Submodule.subset_span ⟨1,funext fun k ↦ congrArg κ (mul_one k)⟩⟩
  let ev : (homSpace i π S) →ₗ[ℂ] V := (LinearMap.applyₗ f₀).comp (homSpace i π S).subtype
  refine ⟨LinearMap.range ev,ev.finiteDimensional_range,fun x ↦ ?_⟩
  choose v hv using fun f : S ↦ ha f.val (hsc _ f.property) x
  have hi (L : V →L[ℂ] ℂ) (f : S) :
      Integrable (fun k ↦ f.val k * L (π (i k)⁻¹ x)) dk :=
    ((hsc _ f.property).mul (L.continuous.comp (hc x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ[ℂ] V := {
    toFun := v
    map_add' f g := by
      apply ext
      intro L
      simp only [map_add,hv,Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hi L f) (hi L g)]
    map_smul' c f := by
      apply ext
      intro L
      simp only [map_smul,hv,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_assoc,integral_const_mul] }
  have ht : T ∈ homSpace i π S := by
    intro t f g h
    apply ext
    intro L
    change L (v g) = (L.comp (π (i t))) (v f)
    rw [hv,hv,← integral_mul_right_eq_self (fun k ↦ f.val k * (L.comp (π (i t)))
      (π (i k)⁻¹ x)) t]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k ↦ ?_
    simp only [h,map_mul,mul_inv_rev,ContinuousLinearMap.comp_apply]
    have he : π (i t) (π (i t)⁻¹ (π (i k)⁻¹ x)) = π (i k)⁻¹ x := by
      change (π (i t) * π (i t)⁻¹) (π (i k)⁻¹ x) = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    exact congrArg (fun y ↦ f.val (k*t) * L y) he.symm
  exact ⟨v f₀,⟨⟨T,ht⟩,rfl⟩,hv f₀⟩

theorem finite_rank (b : Paired π σ B) (hm : FiniteMultiplicity i π)
    (hc : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) π {f | Continuous f}) :
    Admissible dk i π := by
  have ext {y z : V} (h : ∀ L : V →L[ℂ] ℂ, L y = L z) : y = z := by
    apply sub_eq_zero.mp
    apply b.left
    intro u
    let L : V →L[ℂ] ℂ := ⟨B.flip u,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
    change L (y-z) = 0
    rw [map_sub,h L,sub_self]
  exact finite_rank_of_separation i π ext hm hc ha

end BMSZ.Analysis.QuotientDual
