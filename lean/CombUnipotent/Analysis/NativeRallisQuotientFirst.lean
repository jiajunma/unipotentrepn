import CombUnipotent.Analysis.NativeRallisQuotientLeg
import CombUnipotent.Analysis.IntegralTenActualSecond

/-! # First measured quotient for an arbitrary assigned source -/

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
set_option maxHeartbeats 700000 in
theorem first_classes (u : A.CoverData)
    (hA : (A.sig.p,A.sig.q) = q)
    (hx : (assignment u (DualPart.momentDescent xs (q.1+q.2))).has (γ.twist π) v) :
    ∃ z w, (assignment a.middle xs).has (Symplectic.full D.first (γ.twist π)) z ∧
      (assignment a.middle xs).has (intermediate D T) w ∧ w ≤ z := by
  have := A.right
  have hM := (dimension S hS).trans he
  have hr := h.good.1
  rw [← dimension A hA] at hx hr
  exact leg a.middle u D.D (a.first.normalized a.middle.standard u.standard (.inl D.src))
    D.src hr hM.symm hx (T.I.source.step 1) T.first_projection

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
