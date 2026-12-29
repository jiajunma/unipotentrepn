import CombUnipotent.Howe.ProjectionLayers

/-!
# The central equations of the actual matrix annihilator

On the covered compact group use the target vacuum of the given
row. A compatible derived action on any realization is unique.
A nonzero bounded module over the resulting central equations
therefore has a nonzero cycle under the dimension bound.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC Theory.GoodOscillator Orbit.MYD _root_.ACResult
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

abbrev rowSheet := ClassicalLift.target (TargetGroup p) (SourceGroup p)

theorem row_sheet : ClassicalCover (rowSheet p) :=
  (actual_sheets (pair (row_pair p)).dual (pair (row_pair p)).model.howe).2

theorem row_matrix : PolynomialImage.RealMatrix (rowSheet p)
    (ClassicalLift.compactLift (atCover p).standard.line) := by
  have h := (pair (row_pair p)).dual
  obtain ⟨l,B,⟨D⟩,w⟩ := (atCover p).oscillator (beforeCover p) (Or.inl h)
  let R : SchrödingerPair (TargetGroup p) (SourceGroup p) :=
    ⟨atCover p,beforeCover p,h,l,B,D,w⟩
  exact (ClassicalLift.real_lifts R).2

def rowEquations {Z : Type} (z : centerAt (atCover p) Z) : Set (matrixEnvelope p) :=
  centralEquations p z (toMatrix (atCover p))

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {σ : (TargetGroup p).G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}
  {M : HC (rowSheet p) X} {Z : Type} (z : centerAt (atCover p) Z)
  (r : RealizesFinite (atCover p) σ M j) (a : CasselmanWallach (atCover p) σ)
  {δ : rowAlgebra p →ₐ[ℂ] Module.End ℂ E}
  (hd : Compatible (directions (atCover p)) σ δ)
  (hz : Infinitesimal δ z.incl (z.character (x :: xs)))

include r a hd hz

theorem row_equations : rowEquations p z ⊆ M.fibre.ann := by
  have := a.poly
  have := a.separated
  have := Moment.separating (X := E)
  have w := a.toSmoothModerate.weakAction
  have i := hd.unique ((nativeModel (atCover p)).compatible w
    (GoodDirections.Generators.add _ (generators _)))
  rw [i] at hz
  rintro _ ⟨k,rfl⟩
  exact central_matrix (atCover p) r w (ContinuousLinearMap.id ℂ E) (fun _ _ ↦ rfl)
    (row_sheet p) (fun _ ↦ rfl) (row_matrix p) Function.injective_id z _ hz k

theorem nonzero_over_center (ne : Nontrivial E) (lo : quotientLower p (rowEquations p z))
    {v : MarkedCycle} (h : (paintCycles p).has σ v) : v ≠ 0 := by
  have := ne
  exact lower_visible p r (finite_of_realization r a) h lo (row_equations p z r a hd hz)

end BMSZ.Theory.Paper.Howe
