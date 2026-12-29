import CombUnipotent.LeviExtension.ClosureIndexed
import CombUnipotent.LeviExtension.UseClosedImage
import CombUnipotent.LeviExtension.BoundaryWeight

/-! # Computing the open weight on a finite family of integral quotients -/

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
include h hμ in
omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ E] in
/-- The weight of the chosen normalized middle term in the strict
sequence is computed by the actual second quotients. -/
theorem indexed_weight (hc : s = .Cstar) (k : Cases s xs)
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
    {X D : Cases s xs → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, UniformSpace (X i)]
    [∀ i, IsUniformAddGroup (X i)] [∀ i, FirstCountableTopology (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, PolynormableSpace ℂ (X i)]
    [∀ i, AddCommGroup (D i)] [∀ i, Module ℂ (D i)] [∀ i, TopologicalSpace (D i)]
    {t : ∀ i, U.G → X i →L[ℂ] X i}
    (ht : ∀ i, ∃ (b : Pairing (F.space i) (D i)) (τ : R.G → D i →L[ℂ] D i),
      CompactAverages R.dk R.native.K.subtype (F.action i) τ b ∧
        Presents A.dg (coefficients π J) b (F.action i ∘ F.j) (F.action i ∘ F.ι) (t i))
    (htc : ∀ i x, Continuous fun g ↦ t i g x)
    {α : SYD.Cycle} (hx : F.W.has (piAct t) α)
    (w : SYD.Point → B) :
    orbit_weight w α =
      fibre_weight (Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) w G.Gr := by
  have hl := FamilyBounds.Lower.first W h hc k a
    (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
  refine use_closed_image (r := Y.τ) (t := piAct t)
    (u := piAct (fun j ↦ ⇑(W.lifts π j))) (W := F.W) (α := α)
    (closure_indexed F h hμ hc k W cell (f := f) (p := p)
      hi hf hs ho hk hp ht htc (F.phase k).target hr hG.differential.choose hx hW) ?_
  intro X _ _ _ t hx' hq
  exact boundary_weight F h hc k W (π := π) (Y := Y) (t := t) hW hg hr hG hl hx' hq w

end BMSZ.Theory.LeviExtension
