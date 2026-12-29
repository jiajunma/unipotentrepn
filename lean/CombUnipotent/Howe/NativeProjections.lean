import CombUnipotent.Howe.PairCoordinates
import CombUnipotent.Howe.ConvergentProjection

/-!
# The two projections on the given smooth source

The polynomial model is fixed before the source. The compact-finite
module and the algebraic realization are obtained from the actual
representation. The second projection uses the same integral as in
the statement, even when its left quotient vanishes.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  {π : A.G →* (E →L[ℂ] E)}

theorem native_smooth (h : CasselmanWallach P.source π) :
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
      Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
    ∃ M : HC (ClassicalLift.source S A) (FinitePart A π),
      RealizesFinite P.source π M (FinitePart A π).subtype ∧ M.FiniteLength ∧
    ∃ T : HC (ClassicalLift.target S A) (Z.Full M),
      Z.Realizes M T ∧ T.FiniteLength ∧ SmoothProjection P π Z e M (FinitePart A π).subtype T := by
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  have hv := pair_squares P.dual Z.chart.dual
  obtain ⟨e,he,_⟩ := Z.vacuum_coordinates P.model.basis
  obtain ⟨M,⟨hi,hl⟩,_⟩ := source_coordinates P h
  obtain ⟨T,hr,_⟩ := Z.realization ht hv _ M
  exact ⟨e,he,M,hi,hl,T,hr,Z.finite_on_realization hs ht M hl T hr,
    smooth_projection he hi hv hr h hl⟩

open Analysis MeasureTheory Analysis.RootDensity Topology

variable {σ : A.G →* (F →L[ℂ] F)} {J : Pairing E F}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
  {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s c)
  (hc : Contragredient P.source π σ J)

include hc in
theorem native_integral :
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
      Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
    ∃ M : HC (ClassicalLift.source S A) (FinitePart A π),
      RealizesFinite P.source π M (FinitePart A π).subtype ∧ M.FiniteLength ∧
    ∃ T : HC (ClassicalLift.target S A) (Z.Full M),
      Z.Realizes M T ∧ T.FiniteLength ∧
      IntegralProjection P π Z e M (FinitePart A π).subtype T I := by
  obtain ⟨e,he,M,hi,hl,T,hr,ht,hs⟩ := Z.native_smooth hc.left
  exact ⟨e,he,M,hi,hl,T,hr,ht,integral_of_smooth I hc hs⟩

end BMSZ.AC.Model
