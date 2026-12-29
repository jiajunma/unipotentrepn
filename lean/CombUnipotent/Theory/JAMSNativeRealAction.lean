import CombUnipotent.Theory.JAMSNativeVelocities

/-! # The action of the real Lie algebra on all smooth vectors -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary

theorem native_real_action {s : Signature} {X : Action (standardGroup s).G} (h : SmoothModerate
    (standardGroup s) (operators X)) :
    ∃ d : realLie (standardGroup_cover s) →ₗ⁅ℝ⁆ Module.End ℂ X.V, ∀ c : ℝ → (standardGroup s).G,
      Direction c → ∃ x : realLie (standardGroup_cover s), HasDerivAt ((standardGroup
      s).native.represent ∘ c) x.val 0 ∧ ∀ (u : X.V) (L : X.V →L[ℂ] ℂ), HasDerivAt (fun t ↦ L
      (X.act (c t) u)) (L (d x u)) 0 := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  let a := standardGroup_cover s
  have hw : GoodOscillator.WeakAction (S := standardGroup s) (operators X) :=
    ⟨h.strong, classical_path_operator (A := standardGroup s) (X := X) h⟩
  refine ⟨GoodOscillator.WeakAction.lie a hw, ?_⟩
  intro c hc
  obtain ⟨x, hx⟩ := native_velocity_exists (s := s) hc
  refine ⟨x, hx, ?_⟩
  intro u L
  exact GoodOscillator.WeakAction.along_test a hw u L hc hx

end BMSZ.Theory.Paper.JAMS.Family
