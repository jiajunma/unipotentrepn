import CombUnipotent.LeviExtension.BoundaryEquality

/-! # The smaller quaternionic quotient on a single normalized section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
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
open ClassicalGroup.RallisRange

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
  {Y : Characters P.s → Sections P.U} {y : Characters P.s → SYD.Cycle}

set_option maxHeartbeats 1400000 in
include r hb hμ in
omit [T2Space E] [PolynormableSpace ℂ H]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- In type C* the actual induced section has one character index.
The smaller quotient contributes zero at the orbit being read. -/
theorem residual_section_sum (a₀ : sourceClass P π v)
    (z : ∀ j, P.family.IntegralData π B (P.factors.series j) (Y j))
    (m : ∀ j, P.family.W.has (Y j).τ (y j))
    (hc : P.s = .Cstar) (h : Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ j, y j := by
  let j := SiegelFactors.first P.s
  have hy := m j
  let W := LowerFamily.Z P hc
  obtain ⟨f,u,hi,hf,hs,ho,hk,he,_⟩ := h
  have : Subsingleton (Characters P.s) := by
    rw [hc]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have sing : (∑ j, y j) = y j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun k _ hne ↦ (hne (Subsingleton.elim k j)).elim)
  rw [sing]
  exact boundary_equality P.family T P.setup r.strong hb hμ hc P.factors.k W
    (Y := Y j) (L := P.factors.series j) (β := y j) (α := ∑ i, b i)
    (z j) (f := f) (p := u) hi.injective hf hs ho hk he a₀ hA (P.family.W.sum hx) hy

end BMSZ.Theory.LeviExtension
