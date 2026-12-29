import CombUnipotent.Analysis.NativeRallisStarCompact

/-! # The two closed images and the endpoint quotient in Lemma 7.9(d) -/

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


namespace CompactExact

variable {P : SiegelProblem} {hc : P.s = .Cstar}
    {u : ∀ i, Copy P.factors i}
    {p : (SiegelResidual.factor P.factors).X →L[ℂ] (∀ j, (LowerFamily.Z P hc).space j)}
    (H : CompactExact P hc u p)

include H

theorem strict (hf : IsClosed (Set.range (SiegelResidual.upper P.factors u)))
    (hp : Function.Surjective p) : P.Rallis ∧ Strict P (LowerFamily.Z P hc) := by
  have h : p.ker = (SiegelResidual.upper P.factors u).range := by
    rw [H.kernel]
    exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl hf)
      (Submodule.le_topologicalClosure _)
  exact ⟨.residual hc _ (LowerFamily.matched P hc) _ p H.injective H.upper_intertwines hp h
    H.lower_intertwines,strict_of_maps P _ _ _ H.injective H.upper_intertwines hp h
    H.lower_intertwines⟩

theorem lower_endpoint (hk : P.xs.sum = 2) : Function.Surjective p := by
  let e := SiegelCharacter.residualLine (LowerFamily.Z P hc) hk
  have : FiniteDimensional ℂ (∀ j, (LowerFamily.Z P hc).space j) :=
    FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  intro y
  obtain ⟨x,_,hx⟩ := H.onto y (by unfold QuotientDual.FiniteOrbit; infer_instance)
  exact ⟨x,hx⟩

theorem zero_mean (hk : P.xs.sum = 2) :
    (SiegelResidual.upper P.factors u).range.topologicalClosure =
      (SiegelCharacter.average (SiegelResidual.chart P.factors)).ker := by
  obtain ⟨m⟩ := Directional.native_multiplication P.factors.chart
  have hw := (Directional.induced_first (SiegelResidual.chart P.factors)
    m (P.factors.natural _).continuous).weak
  rw [← H.kernel]
  exact SiegelCharacter.residual_kernel (LowerFamily.Z P hc) hk _ p
    (H.lower_endpoint hk) H.lower_intertwines hw

theorem endpoint_quotient (hk : P.xs.sum = 2) :
    IsOpenMap p ∧
    ∃ e : ((SiegelResidual.factor P.factors).X ⧸
      (SiegelResidual.upper P.factors u).range.topologicalClosure) ≃L[ℂ]
      (∀ j, (LowerFamily.Z P hc).space j), ∀ x, e (Submodule.Quotient.mk x) = p x := by
  have a := (CW.factor_module P.factors).frechet
  have b := (CW.lower_module (LowerFamily.Z P hc)).frechet
  have hp := H.lower_endpoint hk
  exact ⟨open_map a b p hp,RallisRange.quotient a b p hp _ H.kernel⟩

end CompactExact
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
