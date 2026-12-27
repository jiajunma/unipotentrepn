import CombUnipotent.Analysis.IntegralFockCutoff
import CombUnipotent.Analysis.IntegralFockOrbit

/-! # A compact convolution carries each filtered vector to a type copy -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V K Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [Group K] {S : Submodule ℂ (K → ℂ)} {F : Layers V Y} {a : K → Module.End ℂ Y}
open QuotientDual MeasureTheory StarExact

variable {H : Type*} [Group H] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {i : K →* H} {t : H →* (Y →L[ℂ] Y)}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]

theorem test_mem (B : Submodule ℂ Y) [FiniteDimensional ℂ B] (y : Y)
    (h : ∀ L : Y →L[ℂ] ℂ, (∀ x ∈ B, L x = 0) → L y = 0) : y ∈ B := by
  have := separating_quotient B.isClosed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  exact h (L.comp B.mkQL) fun x hx ↦
    (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero L)

def restrict (i : K →* H) (t : H →* (Y →L[ℂ] Y)) (k : K) := (t (i k)).toLinearMap

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem kernels {κ : K → ℂ} (hκ : Continuous κ) (hf : FiniteKernel κ) :
    ∃ S : Submodule ℂ (K → ℂ), FiniteDimensional ℂ S ∧ κ ∈ S ∧
      (∀ f ∈ S, Continuous f) ∧ ∀ k f, f ∈ S → (fun g ↦ f (g*k)) ∈ S := by
  let S := Submodule.span ℂ (Set.range fun a : K ↦ fun k ↦ κ (k*a))
  refine ⟨S,hf,Submodule.subset_span ⟨1,funext fun g ↦ congrArg κ (mul_one g)⟩,?_,?_⟩
  · intro f h
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      exact hκ.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h₁ => exact continuous_const.smul h₁
  intro k f h
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,rfl⟩ := h
    exact Submodule.subset_span ⟨k*a,funext fun g ↦ congrArg κ (mul_assoc g k a).symm⟩
  | zero => exact S.zero_mem
  | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | smul a _ _ h₁ => exact S.smul_mem a h₁

theorem convolutions (hs : ∀ f ∈ S, Continuous f)
    (hc : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}) (x : Y) :
    ∃ T : copies S (restrict i t),
      ∀ f (L : Y →L[ℂ] ℂ), L (T.val f) = ∫ k, f.val k * L (t (i k)⁻¹ x) ∂dk := by
  have := separating (X := Y)
  choose v hv using fun f : S ↦ ha f.val (hs _ f.prop) x
  have hi (L : Y →L[ℂ] ℂ) (f : S) :
      Integrable (fun k ↦ f.val k * L (t (i k)⁻¹ x)) dk :=
    ((hs _ f.prop).mul (L.continuous.comp (hc x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ[ℂ] Y := {
    toFun := v
    map_add' f g := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro L
      simp only [map_add,hv,Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hi L f) (hi L g)]
    map_smul' c f := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro L
      simp only [map_smul,hv,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_assoc,integral_const_mul] }
  refine ⟨⟨T,?_⟩,hv⟩
  intro a f g h
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change L (v g) = (L.comp (t (i a))) (v f)
  rw [hv,hv,← integral_mul_right_eq_self (fun k ↦ f.val k * (L.comp (t (i a)))
    (t (i k)⁻¹ x)) a]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  simp only [h,map_mul,mul_inv_rev,ContinuousLinearMap.comp_apply]
  have he : t (i a) (t (i a)⁻¹ (t (i k)⁻¹ x)) = t (i k)⁻¹ x := by
    change (t (i a) * t (i a)⁻¹) (t (i k)⁻¹ x) = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  exact congrArg (fun y ↦ f.val (k*a) * L y) he.symm

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
