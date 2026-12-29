import CombUnipotent.Analysis.NativeRallisQuotientSecond
import CombUnipotent.Analysis.NativeRallisBoundaryStar

/-! # Assigned cycles on both integral quotients of the prescribed doubled rows -/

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

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

namespace Rows

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : Rows s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}
  {μ : ℝ} (c : Contragredient Z.block.source π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  {Y : Characters s → Sections U}

open Theory.LeviExtension

open Quotients

include c in
set_option maxHeartbeats 1200000 in
/-- Read the full and integral cycles in order. The two comparisons
here are with the respective full lifts. No comparison with their
geometric predictions enters the construction. -/
theorem measured_classes (a : sourceClass Z.normalizedProblem π v)
    (T : Z.normalizedProblem.family.Iterates π B μ) (i : Cases s xs) :
    let P := Z.normalizedProblem
    let d := P.family.d i
    let u := P.family.phase i
    let y := doubledOrbit s xs (q.1+q.2)
    ∃ f g r t,
      (assignment u.middle xs).has (Symplectic.full d.first ((P.family.γ i).twist π)) f ∧
      (assignment u.middle xs).has (intermediate d (T i)) g ∧ g ≤ f ∧
      (assignment u.target y).has (Symplectic.full d.second (intermediate d (T i))) r ∧
      secondClass P T i t ∧ t ≤ r := by
  let P := Z.normalizedProblem
  let u := (P.family.phase P.factors.k).source
  have hg := Deck.genuine_of_class u c.left a
  obtain ⟨w,hw⟩ := twisted u (P.family.γ i) hg (v := v)
    (ys := DualPart.momentDescent xs (q.1+q.2)) a (character_at P.family i (ambient_tests P))
  have he := (test_data (q := q) Z.setup.part Z.setup.star_even (Submodule.zero_mem _) i.prop).1
  obtain ⟨f,g,hf,hg',hle⟩ := first_classes (P.family.d i) (P.family.phase i) (T i) P.setup
    (P.family.signs i) he u P.family.source hw
  obtain ⟨r,t,hr,ht,hl⟩ := next_classes (P.family.d i) (P.family.phase i) (T i) P.setup
    (P.family.signs i) he P.family.final hg'
  exact ⟨f,g,r,t,hf,hg',hle,hr,ht,hl⟩

include c in
/-- Every choice of the iterated integrals has a unique assignment
on each second radical quotient, including the switched test. -/
theorem second_classes (a : sourceClass Z.normalizedProblem π v)
    (T : Z.normalizedProblem.family.Iterates π B μ) :
    ∃! b : Cases s xs → MarkedCycle, ∀ i, secondClass Z.normalizedProblem T i (b i) := by
  have h (i) : ∃ t, secondClass Z.normalizedProblem T i t := by
    obtain ⟨_,_,_,t,_,_,_,_,ht,_⟩ := Z.measured_classes c a T i
    exact ⟨t,ht⟩
  choose b hb' using h
  exact ⟨b,hb',fun _ hh ↦ funext fun i ↦ Z.normalizedProblem.family.D.unique (hh i) (hb' i)⟩

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
