import CombUnipotent.Analysis.NativeRallisBoundaryPower

/-! # Global power bound and the scalar test on a chosen C* section -/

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}
  {μ : ℝ} (c : Contragredient Z.block.source π σ B)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  {Y : Characters s → Sections U}

open Theory.LeviExtension

include c hb hμ

open BMSZ.ClassicalSpace.PolarOrbit Graded OrbitFibre

set_option maxHeartbeats 950000 in
/-- Every normalized section in the smaller-quotient case admits a
good filtration, with an orbit ideal power bound on every such
filtration. Neither a sign nor a differential is extra input. -/
theorem star_power (a : markedSource Z.normalizedProblem π v) (hc : s = .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y) (j : Characters s) :
    let u := (Z.diagrams.phase Z.factors.k).target
    let ys := doubledOrbit s xs (q.1+q.2)
    Boundary.Supported u ys (Y j).τ ∧
      ∀ F, Layers.Good (U.native.paths u.finite) U.native.K.subtype (Y j).τ F →
        ∃ n, power F.Gr (Polarized.output U.space ys) n = ⊥ := by
  obtain ⟨y,m⟩ := Z.star_section_readings c hb hμ a hc t
  let u := (Z.diagrams.phase Z.factors.k).target
  have h : (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has (Y j).τ (y j) := m j
  exact ⟨Boundary.of_reading (Y := Y j) h,fun _ ↦ Boundary.every_filtration (Y := Y j) h⟩

variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

/-- The weight can be fixed before choosing a filtration. The only
character in type C* contributes the entire mass. -/
theorem star_test (a : markedSource Z.normalizedProblem π v) (hc : s = .Cstar)
    (t : OnParabolic Z.normalizedProblem π σ Y) (j : Characters s)
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p) :
    ∃ z, Z.normalizedProblem.family.W.has (Y j).τ z ∧
      (orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤ orbit_weight w z ↔
        Z.normalizedProblem.family.Outputs π B μ v) := by
  obtain ⟨y,m⟩ := Z.star_section_readings c hb hμ a hc t
  have hg := Deck.genuine_of_orbit Z.block.source c.left a.2
  have he := Z.section_lower_iff c hg hb hμ a y (fun l ↦ ⟨Y l,t l,m l⟩) w hw
  have : Subsingleton (Characters s) := by
    rw [hc]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have hs : (∑ l, y l) = y j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun l _ hn ↦ (hn (Subsingleton.elim l j)).elim)
  rw [hs] at he
  exact ⟨_,m j,he⟩

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
