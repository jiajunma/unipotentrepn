import CombUnipotent.Howe.ProjectionEnvelope
import CombUnipotent.Howe.FiniteProjection
import CombUnipotent.Howe.InjectiveLength
import CombUnipotent.Howe.RelationSmooth

/-!
# Finite length of a realization on the actual compact-finite vectors

The action on one real noncompact basis line is the value of the
trace differential at a suitable coordinate. Thus every algebraic
submodule maps to a submodule in the smooth finite length test.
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

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open BMSZ.Howe.Scale Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation
variable {S : ClassicalGroup} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {σ : S.G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}
  {n : ℤ} {s : Cover (ClassicalLift.Points S) S.space}
  {M : HC s X} (r : RealizesFinite d σ M j) (a : CasselmanWallach d σ)

include r a

theorem finite_of_realization : M.FiniteLength := by
  have := a.poly
  have := a.separated
  have := Moment.separating (X := E)
  obtain ⟨D,hD⟩ := a.length
  obtain ⟨B,hB⟩ := r.derivative
  have he (u : Coordinate S.V) (x : X) :
      j (M.D (HC.direction S.space u) x) = D.act u (j x) :=
    (hB u x).trans (B.intertwines_act (ContinuousLinearMap.id ℂ E)
      (fun _ _ ↦ rfl) D u (j x))
  let f (N : M.Parts) : HarishChandra.Parts (π := σ) S.native.K.subtype D :=
    ⟨N.val.map j,by
      rintro _ ⟨x,hx,rfl⟩
      change j x ∈ FinitePart S σ
      rw [← r.image]
      exact LinearMap.mem_range_self j x,by
      rintro k _ ⟨x,hx,rfl⟩
      exact ⟨_,N.prop.1 _ _ hx,r.compact k x⟩,by
      rintro i _ ⟨x,hx,rfl⟩
      obtain ⟨u,hu⟩ := line_coordinate d D i
      exact ⟨_,N.prop.2 _ _ hx,(he u x).trans (DFunLike.congr_fun hu (j x))⟩⟩
  have hm : StrictMono f := fun _ _ h ↦ (Submodule.map_strictMono_of_injective r.injective) h
  exact ⟨Subrelation.wf (fun {U V} (e : U > V) ↦ hm e) (InvImage.wf f hD.acc),
    Subrelation.wf (fun {U V} (e : U < V) ↦ hm e) (InvImage.wf f hD.dcc)⟩

end BMSZ.Theory.Paper.Howe
