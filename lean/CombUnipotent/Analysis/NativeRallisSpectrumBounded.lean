import CombUnipotent.Analysis.NativeRallisSpectrumGrowth

/-! # Inverse eigenvalue growth in both directions on the smooth scalar series -/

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

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)


variable (C : D.Types)

/-- Realization on the smooth compact picture of multipliers of order at most
half the quaternionic parameter, in the integral label norm. -/
def Synthesis : Prop :=
  ∀ b : Types Y → ℂ, (∃ M : ℝ, 0 ≤ M ∧ ∀ x (hx : Antitone x),
    ‖b ⟨C.label x,C.simple x hx⟩‖ ≤ M * (1+‖x‖)^n) → Multiplier S b

variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)
    (e : Y.X ≃L[ℂ] Z.X) (he : ∀ x, B.compact (e x) = S.compact x)


variable (hg : D.Arcs) (hR : D.Rows) (hm : CW.ModuleOf R Y.τ)
include C hs hc hr hψ he hg hR hm

theorem polynomial_division {r : Bool} {T : Y.X →L[ℂ] Y.X} (hT : Switch e r T)
    (ht : Commutes Y T.toLinearMap) (c : Types Y → ℂ) (htc : Acts T c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x (hx : Antitone x),
      ‖(c ⟨C.label x,C.simple x hx⟩)⁻¹‖ ≤ M * (1+‖x‖)^n := by
  obtain ⟨M,hm',h⟩ := division_growth
    (recurrence S B D C c hs hc hr hψ e he hg hR hm hT ht htc)
  refine ⟨M,hm',fun x hx ↦ ?_⟩
  simpa only [atLabel_eq S D C c hx] using h x hx

theorem closed_of_synthesis (hd : Synthesis S D C)
    {r : Bool} {T : Y.X →L[ℂ] Y.X} (hT : Switch e r T)
    (ht : Commutes Y T.toLinearMap) : IsClosed (Set.range T) := by
  have ha := countable S C
  obtain ⟨c,hc'⟩ := scalars ha T ht
  exact closed_range S ha T ht hm c hc' (hd _
    (polynomial_division S B D C hs hc hr hψ e he hg hR hm hT ht c hc'))
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
