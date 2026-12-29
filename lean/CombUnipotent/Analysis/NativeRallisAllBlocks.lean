import CombUnipotent.Analysis.NativeRallisFixedNative

/-! # Doubling on prescribed blocks including the equal-dimension endpoint -/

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
/-- Theorem 7.12(a)--(d) for every split of (7.20), including κ = 0.
Both signed iterates use the two prescribed embeddings. The scalar factors
are normalized on their own doubling chart. In type C* the last surjection
is from smaller full lifts, with the row of dimension zero allowed. -/
theorem theorem_7_12_all (b : Block.System A U R) (h : Split t A.sig U.sig κ) :
    ∃ (xs : DualPart) (Z : Fixed t.kind xs (A.sig.p,A.sig.q) A U R),
      xs.sum = t.dim ∧ Z.block = b ∧ kappa t.kind xs.sum A.sig.dim = κ ∧
      Z.family.j = b.j ∧ Z.family.ι = b.ι ∧ Function.Injective Z.factors.ψ ∧
      (∀ j, Z.chart.frame.native.Natural (Z.factors.ψ j) ∧
        Nonempty (ScalarSection Z.chart (Z.factors.ψ j) (Z.series j))) ∧
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H},
      Contragredient b.source π σ B → Genuine A.native.defining π →
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B →
      -(κ : ℝ) - 1 < μ →
      Nonempty (Z.family.Iterates π B μ) ∧
        (∀ (T : Z.family.Iterates π B μ) i, Z.family.Doubled i (T i)) ∧
        ∃ Y : Characters t.kind → Sections U,
          (∀ j, InducedCharts π σ Z.chart (Z.factors.ψ j) (Y j)) ∧
          (∀ j, Z.family.IntegralData π B (Z.series j) (Y j)) ∧
          (t.kind ≠ .Cstar → ∀ T : Z.family.Iterates π B μ, Z.family.InducedSum T Y) ∧
          ∀ (hc : t.kind = .Cstar) (T : Z.family.Iterates π B μ),
            ThirdQuotient (piAct (Z.family.output T)) (Y (SiegelFactors.first t.kind)).τ
              (piAct fun j ↦ ⇑((Z.lower hc).lifts π j)) := by
  obtain ⟨xs,Z,hx,hb,hκ⟩ := fixed_blocks b h
  refine ⟨xs,Z,hx,hb,hκ,?_,?_,Z.prescribed.2.1,Z.prescribed.2.2,?_⟩
  · rw [Z.maps.1,hb]
  · rw [Z.maps.2,hb]
  intro E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B a hπ hc hμ
  have a' : Contragredient Z.block.source π σ B := by rw [hb]; exact a
  apply Z.theorem_7_12 a' hπ hc
  change -(kappa t.kind xs.sum A.sig.dim : ℝ) - 1 < μ
  rwa [hκ]

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
