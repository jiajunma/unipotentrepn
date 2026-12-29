import CombUnipotent.Analysis.NativeRallisSplitSum

/-! # The two signed integrations and the direct-sum comparison -/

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
namespace Fixed

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Fixed s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

variable (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include hπ hb hμ

theorem double_integrals :
    Nonempty (Z.family.Iterates π B μ) ∧
      ∀ (T : Z.family.Iterates π B μ) i, Z.family.Doubled i (T i) :=
  ⟨Z.family.iterates_exist_of_splits Z.split hπ hb hμ,fun T i ↦
    Z.family.signed_integral_of_splits T i Z.split hπ hb hμ Z.diagrams.tests⟩

theorem induced_direct (hn : s ≠ .Cstar) {Y : Characters s → Sections U}
    (p : ∀ j, Z.family.IntegralData π B (Z.series j) (Y j))
    (T : Z.family.Iterates π B μ) :
    Z.family.InducedSum T Y := by
  obtain ⟨e,he⟩ := Z.direct hn
  exact Z.family.star_sum_of_splits T Z.split hπ hb hμ p e he

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
