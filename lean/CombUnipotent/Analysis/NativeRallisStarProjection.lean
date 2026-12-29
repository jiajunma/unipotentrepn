import CombUnipotent.Analysis.NativeRallisStarTest

/-! # The canonical projection to each smaller full lift in Lemma 7.9(d) -/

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

open LowerFamily
variable (P : SiegelProblem) (hc : P.s = .Cstar) (j : Lower P.xs)
  {L : Sections P.R} (B : Dual P.factors L)
  (e : SiegelResidual.Image P.factors (Z P hc) B (SiegelResidual.reverse j))

set_option maxHeartbeats 300000 in
theorem lower_projection :
    Nonempty (SiegelResidual.Projection P.factors (Z P hc) B j
      (finite_dual P hc j (smaller P hc)) e) := by
  have : BaireSpace (SiegelResidual.factor P.factors).X := frechet_baire _
  have ht := Relation.principal (SiegelResidual.chart P.factors) (P.factors.natural _).continuous
  obtain ⟨φ,hφ⟩ := compact_functionals P.R.dk (B.compact.comp e.map)
  have h := smaller P hc
  obtain ⟨p,hp,he⟩ := continuous_dual (B := SiegelResidual.integral P.factors (Z P hc) B _ e)
    (ρ := SiegelResidual.row (Z P hc) (SiegelResidual.reverse j)) (σ := SiegelResidual.row (Z P hc) j)
    (SiegelResidual.chart P.factors)
    (paired P hc j h) (integral_continuous _ _ _ _ e) (integral_adjoint _ _ _ _ e)
    (compact_smoothing P hc j h) ht (scalar_concentration P (first P.s))
    (complete ((Z P hc).d j).ambient) (trivial_strong ((Z P hc).d j).ambient)
    (scalar_growth ((Z P hc).d j)) φ (fun w y ↦ (hφ _ w).trans (SiegelResidual.integral_apply _ _ _ _ e w y).symm)
  exact ⟨p,hp,he⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
