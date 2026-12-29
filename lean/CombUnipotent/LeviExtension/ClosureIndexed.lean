import CombUnipotent.LeviExtension.ClosureAverages

/-! # The closed image for a finite family of integral presentations -/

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ)
variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)


open TensorIdentification

set_option maxHeartbeats 650000 in
include h hμ in
omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ E] in
/-- Sum the integral presentations before passing to the image
closure. Each component is allowed its own compact dual. -/
theorem closure_indexed (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {L : Sections R} {Y : Sections U}
    (cell : F.IntegralData π J L Y)
    {f : (∀ i, F.space i) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ j, W.space j)}
    (hi : Function.Injective f) (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hs : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g x, p (L.τ g x) = W.action g (p x))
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
    (D₀ : U.CoverData) (hr : ∀ y, Continuous fun g ↦ Y.τ g y)
    (b₀ : Differential (U.native.paths D₀.finite) Y.τ)
    {α : SYD.Cycle} (hx : F.W.has (piAct t) α)
    (hW : F.W = Weak.actual D₀ (doubledOrbit s xs (q.1+q.2))) :
    ∃ d : (∀ i, X i) →L[ℂ] Y.X,
      Function.Injective d ∧ (∀ g x, d (piAct t g x) = Y.τ g (d x)) ∧
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → Y.τ g y ∈ d.range.topologicalClosure,
        F.W.has (restricted Y.τ d.range.topologicalClosure m) α ∧
        ThirdQuotient (restricted Y.τ d.range.topologicalClosure m) Y.τ
          (piAct (fun j ↦ ⇑(W.lifts π j))) := by
  choose P τ hT hP using ht
  exact closure_from_averages F h hμ hc k W cell (f := f) (p := p) hi hf hs ho hk hp
    (X := ∀ i, X i) (t := piAct t) (CompactAverages.sum hT) (Presents.sum hP)
    (fun x ↦ continuous_pi fun i ↦ htc i (x i)) D₀ hr b₀ hx hW

end BMSZ.Theory.LeviExtension
