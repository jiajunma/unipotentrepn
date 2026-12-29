import CombUnipotent.LeviExtension.IndexedWeight

/-! # Computing the open weight on the actual measured iterates -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E] [CompleteSpace E]
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ)
variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)


variable {B : Type} [CommRing B]

set_option maxHeartbeats 950000 in
include h hπ hb hμ in
/-- The weight of the chosen normalized middle term in the strict
sequence is computed by the actual second quotients. -/
theorem iterated_weight (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {L : Sections R} {Y : Sections U}
    (cell : F.IntegralData π J L Y)
    {f : (∀ i, F.space i) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ j, W.space j)}
    (hi : Function.Injective f) (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hs : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g x, p (L.τ g x) = W.action g (p x))
    {v : MarkedCycle} (a : (assignment (F.phase k).source
      (DualPart.momentDescent xs (q.1 + q.2))).has π v)
    (hW : F.W = Weak.actual (F.phase k).target (doubledOrbit s xs (q.1+q.2)))
    (hg : InductionStep.Genuine U.native.defining Y.τ)
    (hr : ∀ y, Continuous fun g ↦ Y.τ g y)
    {G : Layers U.V Y.X}
    (hG : Layers.Good (U.native.paths (F.phase k).target.finite) U.native.K.subtype Y.τ G)
    {α : SYD.Cycle} (hx : F.W.has (piAct (F.output Z)) α)
    (w : SYD.Point → B) :
    orbit_weight w α =
      fibre_weight (Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) w G.Gr := by
  let : ∀ i, UniformSpace (F.OutputSpace Z i) := F.outUniform Z
  let : ∀ i, IsUniformAddGroup (F.OutputSpace Z i) := F.outGroup Z
  let : ∀ i, CompleteSpace (F.OutputSpace Z i) := F.outComplete Z
  let : ∀ i, FirstCountableTopology (F.OutputSpace Z i) :=
    fun i ↦ first_quotient (Z i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (F.OutputSpace Z i) :=
    fun i ↦ polynormable_quotient (Z i).I.left.form.ker
  exact indexed_weight F h hμ hc k W cell (f := f) (p := p) hi hf hs ho hk hp a hW hg hr hG
    (X := F.OutputSpace Z) (D := fun i ↦ (Z i).I.target.Right 1) (t := F.output Z)
    (fun i ↦ F.integral_test Z i h hπ hb hμ) (F.output_strong Z) hx w

end BMSZ.Theory.LeviExtension
