import CombUnipotent.Analysis.StarCompactRange
import CombUnipotent.Analysis.IntegralGradedSum

/-! # Lifting compact finite vectors through a surjective intertwiner -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

open MeasureTheory QuotientDual
variable {K D X Y : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Group D]
  [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {i : K →* D} {t : D →* (X →L[ℂ] X)} {r : D →* (Y →L[ℂ] Y)}
  [SeparatingDual ℂ X] [SeparatingDual ℂ Y]

theorem orbit_of_average
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    {κ : K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ) (x : X) :
    ∃ v, FiniteOrbit i t v ∧ ∀ L : X →L[ℂ] ℂ, L v = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
  let S := OpenCell.Kernels.span κ
  have : FiniteDimensional ℂ S := hf
  have hsc (f : K → ℂ) (h : f ∈ S) : Continuous f := by
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      exact hc.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul a _ _ h₁ => exact continuous_const.smul h₁
  choose v hv using fun f : S ↦ ha _ (hsc _ f.prop) x
  have hh (L : X →L[ℂ] ℂ) (f : S) :
      Integrable (fun k ↦ f.val k * L (t (i k)⁻¹ x)) dk :=
    ((hsc _ f.prop).mul (L.continuous.comp (hs x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ[ℂ] X := {
    toFun := v
    map_add' f g := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro L
      simp only [map_add,hv,Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hh L f) (hh L g)]
    map_smul' c f := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro L
      simp only [map_smul,hv,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_assoc,integral_const_mul] }
  let a : S := ⟨κ,by simpa only [mul_one] using OpenCell.Kernels.translate κ 1⟩
  refine ⟨v a,?_,hv a⟩
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  let b : S := ⟨_,OpenCell.Kernels.translate κ k⟩
  refine ⟨b,?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change L (v b) = (L.comp (t (i k))) (v a)
  rw [hv,hv,← integral_mul_right_eq_self (fun u ↦ κ u * (L.comp (t (i k)))
    (t (i u)⁻¹ x)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change κ (u*k) * L (t (i u)⁻¹ x) = κ (u*k) * L (t (i k) (t (i (u*k))⁻¹ x))
  change _ = κ (u*k) * L ((t (i k) * t (i (u*k))⁻¹) x)
  rw [← map_mul,map_mul i,mul_inv_rev,mul_inv_cancel_left]

variable [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

theorem finite_lift
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    {q : X →L[ℂ] Y} (hq : Function.Surjective q) (he : ∀ g x, q (t g x) = r g (q x))
    {y : Y} (hy : FiniteOrbit i r y) :
    ∃ x, FiniteOrbit i t x ∧ q x = y := by
  obtain ⟨x,rfl⟩ := hq y
  have hc : Continuous fun k ↦ r (i k) (q x) := by
    simp only [← he]
    simpa only [Function.comp_def,map_inv,inv_inv] using
      q.continuous.comp ((hs x).comp continuous_inv)
  obtain ⟨κ,hκ,hf,h⟩ := StarExact.reproduced_inverse (finite_reproduced dk i r (q x) hc hy)
  obtain ⟨v,hv,hv'⟩ := orbit_of_average hs ha hκ hf x
  refine ⟨v,hv,(SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦ ?_⟩
  exact (hv' (L.comp q)).trans (by
    simp only [ContinuousLinearMap.comp_apply,he]
    exact (h L).symm)

end BMSZ.Analysis.SectionTen.Moment
