import CombUnipotent.LeviExtension.SectionMarked

/-! # Both determinant readings and the ordinary sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

open GoodIntegral
open Analysis.StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors GoodIntegral.Directional
open ClassicalGroup.RallisRange
open _root_.ACResult
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : RallisRange.Rows s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {v : MarkedCycle}

variable {μ : ℝ}
  (c : Contragredient Z.block.source π σ B) (hπ : InductionStep.Genuine A.native.defining π)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

include c hπ hb hμ in
/-- On every measured output, the switched and ordinary terms
separately have the predicted weak classes. -/
theorem _root_.BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows.sums_of_section_lower
    (a : markedSource Z.normalizedProblem π v)
    (y : Characters s → SYD.Cycle)
    (t : ∀ j, ∃ Y : Sections U, InducedCharts π σ Z.factors.chart (Z.factors.ψ j) Y ∧
      Z.normalizedProblem.family.W.has Y.τ (y j))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤ orbit_weight w (∑ j, y j))
    (T : Z.normalizedProblem.family.Iterates π B μ)
    (b : Cases s xs → MarkedCycle)
    (hx : ∀ i, secondClass Z.normalizedProblem T i (b i)) :
    let P := Z.normalizedProblem
    (∀ i, MYD.forget (b i) = predicted P v i) ∧
    (∑ i, MYD.forget (b i) = ∑ i, predicted P v i) ∧
    (∑ i with ordinary P i, MYD.forget (b i) =
      ∑ i with ordinary P i, predicted P v i) := by
  have o := (Z.marked_of_section_lower c hπ hb hμ a y t w hw e).2.2.2 T
  have u (i) : MYD.forget (b i) = predicted Z.normalizedProblem v i :=
    Z.normalizedProblem.family.W.equiv (forget_output Z.normalizedProblem T i (b i) (hx i))
      (o i).2 (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)
  exact ⟨u, Finset.sum_congr rfl (fun i _ ↦ u i), Finset.sum_congr rfl (fun i _ ↦ u i)⟩

end BMSZ.Theory.LeviExtension
