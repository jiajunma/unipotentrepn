import CombUnipotent.Analysis.NativeRallisUntwisted

/-!
# Estimates before separating the two tests

The inputs below concern full lifts. Project twice using the same
integration witnesses and the same first quotient.
-/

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

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {v : MarkedCycle}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q)

include hv in
theorem compare_tests (i : Cases P.s P.xs) (a b : MarkedCycle)
    (h : SectionTen.Bounds P.s P.xs P.q i.val.1 (SectionTen.source v i.val.2) a b) :
    MYD.forget b ≤ predicted P v i := by
  obtain ⟨hp,hr,hs⟩ := test_data P.setup.part P.setup.star_even hv i.prop
  have hl := (h.compare P.setup.good P.setup.part P.setup.size P.setup.row hp hr hs).1
  exact Finsupp.mapDomain_mono (f := forgetPoint) hl

include r hb hμ hv in
omit [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ H] [FirstCountableTopology H]
  [T2Space H] [CompleteSpace H] in
theorem projected_bound (T : P.family.Iterates π B μ) (i : Cases P.s P.xs)
    (h : P.family.UpperBounds π B μ v) :
    ∃ b, secondClass P T i b ∧ MYD.forget b ≤ predicted P v i := by
  have hm := Margins.of_split (P.family.split P.setup hv i) hμ
  obtain ⟨_,_,_,vr⟩ := ((P.family.d i).all_integrals (P.family.γ i)
    (P.family.phase i) hm r.strong hb).2 (T i)
  obtain ⟨a,ha⟩ := (h i).first.project ((T i).I.source.step 1) vr.first
  have hu := ha.upper.bounded _ _ vr.first
  obtain ⟨b,hb'⟩ := ((h i).next (T i) a ha.integral hu vr.tests.2.1).project (T i).I.left vr.last
  have hd := hb'.upper.bounded _ _ vr.last
  exact ⟨b.integral,hb'.integral,compare_tests P hv i a.integral b.integral
    ⟨hu.effective,hu.le,hd.le⟩⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
