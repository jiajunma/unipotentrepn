import CombUnipotent.Analysis.NativeRallisDilationDirect
import CombUnipotent.Analysis.NativeRallisSpectrumNative

/-! # The full strict Rallis sequence at every quaternionic size -/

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

variable (P : SiegelProblem)

theorem lemma_7_9_d_strict (hc : P.s = .Cstar) :
    P.Rallis ∧ Strict P (LowerFamily.Z P hc) := by
  obtain ⟨E⟩ := Tube.GradeBasis.exists_basis (F := P.family) (k := P.factors.k)
    P.setup hc (SiegelTube.parameter P hc).2
  have h := ScalarSpectrum.Circles.modes (SiegelResidual.chart P.factors) E hc
    (P.factors.natural _) (P.family.phase P.factors.k).large
  exact ScalarSpectrum.strict_of_modes P hc E h
    (fun i ↦ Classical.choice (Theory.SiegelFrobenius.copy P.factors i (SiegelBoundary.upper P)))

theorem decomposition :
    P.Rallis ∧ ∀ hc : P.s = .Cstar, Strict P (LowerFamily.Z P hc) := by
  by_cases h : P.s = .Cstar
  · obtain ⟨a,b⟩ := lemma_7_9_d_strict P h
    exact ⟨a,fun _ ↦ b⟩
  exact ⟨lemma_7_9_direct P h,fun hc ↦ (h hc).elim⟩

/-- JAMS 7.9(a) through (d) for all of (7.19) and (7.20). -/
theorem lemma_7_9_all {s : Kind} {k : ℕ} {R : ClassicalGroup}
    (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup) (Z : Rows s xs q A U R),
      xs.sum = k ∧ Z.normalizedProblem.Rallis ∧
      (s ≠ .Cstar → ∃ w : (∀ i, Z.normalizedProblem.family.space i) ≃L[ℂ]
          (∀ j, (Z.factors.series j).X),
        ∀ g x, w (piAct Z.normalizedProblem.family.action g x) =
          piAct (fun j k ↦ (Z.factors.series j).τ k) g (w x)) ∧
      ∀ hc : s = .Cstar, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) := by
  obtain ⟨xs,q,A,U,hk,⟨Z⟩⟩ := rows_exist a r e
  obtain ⟨d,b⟩ := decomposition Z.normalizedProblem
  exact ⟨xs,q,A,U,Z,hk,d,fun hn ↦ direct _ d hn,b⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
