import CombUnipotent.LeviExtension.IteratedWeight
import CombUnipotent.LeviExtension.DenseReading

/-! # The open weight of a normalized quaternionic section -/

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
  {Y : Characters P.s → Sections P.U}

variable {W : Type} [CommRing W]

set_option maxHeartbeats 1200000 in
include r hb hμ in
/-- In type C* the open weights of the two sides of the analytic
comparison agree for any chosen section filtration. -/
theorem smaller_section_weight (a : sourceClass P π v)
    (c : OnParabolic P π σ Y) (hc : P.s = .Cstar)
    (h : Strict P (LowerFamily.Z P hc))
    (hW : P.family.W = Weak.actual (P.family.phase P.factors.k).target
      (doubledOrbit P.s P.xs (P.q.1+P.q.2)))
    (F : ∀ j, Layers P.U.V (Y j).X)
    (g : ∀ j, Layers.Good (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Y j).τ (F j))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i))
    (w : SYD.Point → W) :
    let O := Moment.Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))
    orbit_weight w (∑ i, b i) = ∑ j, fibre_weight O w (F j).Gr := by
  let j := SiegelFactors.first P.s
  have z := InducedCharts.integral r P.setup hb hμ (P.factors.natural j)
    (P.factors.normalized j) (c j)
  let V := LowerFamily.Z P hc
  obtain ⟨f,u,hi,hf,hs,ho,hk,he,_⟩ := h
  have : Subsingleton (Characters P.s) := by
    rw [hc]
    exact inferInstanceAs (Subsingleton (Fin 1))
  intro O
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun k _ hne ↦ (hne (Subsingleton.elim k j)).elim)]
  exact iterated_weight P.family T P.setup r.strong hb hμ hc P.factors.k V
    (Y := Y j) (L := P.factors.series j) (α := ∑ i, b i)
    z (f := f) (p := u) hi.injective hf hs ho hk he a hW
    (InducedCharts.genuine (P.factors.natural j) (c j))
    (InducedCharts.strong r (P.factors.natural j) (c j)) (g j) (P.family.W.sum hx) w

end BMSZ.Theory.LeviExtension
