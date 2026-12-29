import CombUnipotent.Analysis.NativeRallisQuotientFirst

/-! # The surviving first cycle as the input to the second regular descent -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.RallisRange
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests BMSZ.Theory.GoodIntegral
open scoped Classical Fibres
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {S A U R : ClassicalGroup} {xs : DualPart} {s : Kind} {q p : Signs}
  {l m n : ℕ} (D : ClassicalGroup.Diagram S A U R l m n)
  {X V : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {π : A.G →* (X →L[ℂ] X)} {γ : UnitaryCharacter A.G} {v : MarkedCycle}
  {μ : ℝ} {B : Pairing X V}
  (a : D.Phases) (T : D.Integrals γ π B μ)
  (h : Setup s xs q)
  (hS : (S.sig.p,S.sig.q) = p) (he : p.1+p.2 = xs.sum)

include h hS he in
set_option maxHeartbeats 1000000 in
/-- Apply regular descent to the actual first integral quotient.
If the partition is a single column the second step sees a padded
list with exactly the same determinantal ideal. -/
theorem next_classes (hU : (U.sig.p,U.sig.q) = finalSig s xs q)
    (hm : (assignment a.middle xs).has (intermediate D T) v) :
    let O := doubledOrbit s xs (q.1+q.2)
    ∃ z w, (assignment a.target O).has (Symplectic.full D.second (intermediate D T)) z ∧
      (assignment a.target O).has ((Symplectic.target D.second).onQuotient T.I.left) w ∧
        w ≤ z := by
  have := S.right
  have hM := (dimension S hS).trans he
  have hT : S.sig.kind = U.sig.kind.dual := by rw [D.tgt,dual_dual]
  have hdrop (i : ℕ) :
      (xs.drop i).sum =
        ((DualPart.momentDescent (doubledOrbit s xs (q.1+q.2)) (finrank ℂ S.V)).drop i).sum := by
    rw [hM,h.good.doubled_descent h.part]
    exact padded xs i
  obtain ⟨w,hw⟩ := padded_class hm hdrop
  have hf := (h.good.doubled_good h.part).1
  rw [← hM] at hf
  exact leg a.target a.middle D.D' (a.second.normalized a.target.standard a.middle.standard (.inl hT))
    hT hf (doubled_dimension h hU) hw T.I.left T.second_projection

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
