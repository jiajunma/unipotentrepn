import CombUnipotent.Analysis.NativeRallisDoublingNative
import CombUnipotent.Analysis.NativeRallisRows

/-! # Doubling on prescribed blocks of positive residual rank -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
namespace RallisRange


variable {t : RootDensity.Signature} {κ : ℕ} {A U R : ClassicalGroup}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1400000 in
/-- Theorem 7.12 for the prescribed blocks and signatures. The indexing
partition is constructed from the signature data. The coefficient bound
uses the given residual rank and the given contragredient, with no
choice of a compact model in the hypotheses. -/
theorem theorem_7_12_on_blocks (b : Block.System A U R)
    (h : Split t A.sig U.sig κ) (hp : 0 < κ) :
    ∃ (xs : DualPart) (Z : Rows t.kind xs (A.sig.p,A.sig.q) A U R),
      xs.sum = t.dim ∧ Z.block = b ∧ kappa t.kind xs.sum A.sig.dim = κ ∧
    let P := Z.normalizedProblem
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H},
      Contragredient b.source π σ B → Genuine A.native.defining π →
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B →
      -(κ : ℝ) - 1 < μ →
      Nonempty (P.family.Iterates π B μ) ∧
      (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
      ∃ Y, OnParabolic P π σ Y ∧
        (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
        (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
        ∀ hc : P.s = .Cstar,
          ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) := by
  obtain ⟨xs,Z,hx,hb,hκ⟩ := on_blocks b h hp
  refine ⟨xs,Z,hx,hb,hκ,?_⟩
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B a hπ hc hμ
  have a' : Contragredient Z.block.source π σ B := by rw [hb]; exact a
  apply Z.theorem_7_12_contragredient a' hπ hc
  change -(kappa t.kind xs.sum A.sig.dim : ℝ) - 1 < μ
  rwa [hκ]

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
