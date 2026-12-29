import CombUnipotent.Analysis.NativeRallisBoundarySupport
import CombUnipotent.Analysis.IntegralTenReading

/-! # The class on the measured quotient is bounded by the actual full class -/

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

variable {S A : ClassicalGroup} (a : S.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  {xs : DualPart} {v : MarkedCycle}

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {p : Seminorm ℂ (CompletedTensor X (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {k : ℝ} {Φ : A.G → Pairing X V}
  (I : MatrixIntegral A.dg Φ (fun g ↦ Ω.coeff (1,g)) p q k)

omit [PolynormableSpace ℂ X] [FirstCountableTopology X] in
/-- The map to the radical quotient is open and onto. Keep the
two assigned classes and their order, with no rank-one assumption. -/
theorem measured_le (h : (assignment a xs).has (Symplectic.full Ω π) v)
    (hp : Projects Ω I π) :
    ∃ w, (assignment a xs).has ((Symplectic.target Ω).onQuotient I) w ∧ w ≤ v := by
  have : IsClosed (I.form.ker : Set (CompletedTensor X (Model l))) :=
    Pairing.closed_kernel I.continuous_form
  obtain ⟨f,hf,ho,_,he⟩ := hp
  obtain ⟨z,w,hz,hw,eq⟩ :=
    (assignment a xs).exact (r := (Symplectic.target Ω).onQuotient I) h f ho hf.surjective he
  exact ⟨w,hw,eq.symm ▸ le_add_of_nonneg_left ((assignment a xs).effective hz)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
