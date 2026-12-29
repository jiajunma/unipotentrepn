import CombUnipotent.Analysis.NativeRallisStarLift

/-! # Compact smoothing for the conjugate of an invariant form -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {σ : R.G →* (X →L[ℂ] X)} {H : Positive.Form X}
    (h : UnitaryForm (fun g ↦ σ g) H)

include h in
theorem paired :
    QuotientDual.Paired (conjugateAction σ) σ (conjugatePair H).flip := by
  have t := paired_conjugate h
  refine ⟨t.continuous.comp continuous_swap,t.right,t.left,fun g w x ↦ ?_⟩
  exact (show conjugatePair H x (conjugateAction σ g⁻¹ w) = conjugatePair H (σ g x) w by
    rw [t.adjoint,inv_inv]).symm

include h in
theorem smoothing (ha : Admissible R.dk R.native.K.subtype σ)
    (hc : Accepts R.dk R.native.K.subtype σ {κ | Continuous κ}) :
    Smoothing R.dk (Relation.tests R.native.K)
      (fun k w ↦ conjugateAction σ (R.native.K.subtype k) w) (conjugatePair H) := by
  intro κ hκ L
  let M : X →L[ℂ] ℂ := (starL ℂ).toContinuousLinearMap.comp (L.comp toBar)
  have hf : FiniteKernel (fun k ↦ conj (κ k)) := Kernels.conjugate hκ.2
  obtain ⟨v,hv⟩ := InductionStep.represent h ha hc M (continuous_star.comp hκ.1) hf
  refine ⟨v,fun w ↦ ?_⟩
  change H (ofBar w) v = _
  rw [← h.hermitian,hv,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  change conj (conj (κ k) * conj (L (toBar (σ (R.native.K.subtype k)⁻¹ (ofBar w))))) =
    κ k * L (toBar (σ (R.native.K.subtype k⁻¹) (ofBar w)))
  rw [map_mul,starRingEnd_self_apply,starRingEnd_self_apply,map_inv R.native.K.subtype]

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
