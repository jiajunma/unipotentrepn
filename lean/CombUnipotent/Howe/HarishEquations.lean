import CombUnipotent.Howe.HarishAt
import CombUnipotent.Howe.CenterNativeProjection

/-! # The equations of the projection test in defining coordinates -/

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

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys) (a : DefiningBasis (groupAt p.kind p.sign))

theorem defining_incl (z : invariantElements (groupAt p.kind p.sign)) :
    a.columnEnvelope (toMatrix (atCover p) ((definingCenter (atCover p) a).incl z)) = z.val :=
  (matrixComparison (nativeModel (atCover p)) a).apply_symm_apply _

def definingKernel : Set (matrixEnvelope p) :=
  {u | a.columnEnvelope u ∈ (family (groupAt p.kind p.sign).sig.kind).kernel
    (groupAt p.kind p.sign).sig.dim (Neutral.values ys)}

theorem defining_equations :
    centralEquations p (definingCenter (atCover p) a) (toMatrix (atCover p)) =
      definingKernel p a := by
  ext u
  unfold definingKernel
  rw [← invariant_equations (signature_classicalSize _) _ (paint_length p)]
  constructor
  · rintro ⟨z,rfl⟩
    apply Set.mem_ofPred.mpr
    refine ⟨z,?_⟩
    rw [map_sub,defining_incl,AlgEquiv.commutes]
    rfl
  intro h
  obtain ⟨z,hz⟩ := Set.mem_ofPred.mp h
  refine ⟨z,a.columnEnvelope.injective ?_⟩
  rw [map_sub,defining_incl,AlgEquiv.commutes]
  exact hz

variable {x : ℕ} {xs : DualPart} (q : Paint (x :: xs))
  (b : DefiningBasis (groupAt q.kind q.sign))

theorem rowEquations_kernel :
    rowEquations q (definingCenter (atCover q) b) = definingKernel q b :=
  defining_equations q b

end BMSZ.Theory.Paper.Howe
