import CombUnipotent.Theory.WavefrontGermWeighted
import CombUnipotent.Theory.GoodIntegralInducedChosen

/-! # The actual compact smoothing kernel indexed by a natural character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open FullBound
open Directional WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable (g : HasPrefix m)
open WavefrontRow.Incidence.Germs
variable (w : TraceTests u) (μ : ProductMeasure u w)
    (j : {ψ // u.frame.native.Natural ψ})

def rowEvaluations :
    Evaluations m.U.native.K g.choose.E (ChosenAction m u g j).X := by
  let : UniformSpace g.choose.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup g.choose.E := isUniformAddGroup_of_addCommGroup
  exact compactEval u (E := g.choose.E) g.choose.π j.val
    (chosen_vector m u g j).some g.choose_spec.series.theorem_10_9.1.genuine j.prop
    (sectionAt_spec m u g.choose_spec j).weak_action.orbit

def rowKernel (f : w.target.test) :
    m.U.native.K → m.U.native.K → g.choose.E → (g.choose.E →L[ℂ] ℂ) → ℂ := by
  let : UniformSpace g.choose.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup g.choose.E := isUniformAddGroup_of_addCommGroup
  exact smoothKernel u w μ (E := g.choose.E) g.choose.π j.val
    g.choose_spec.series.theorem_10_9.1.genuine j.prop f

/-- Two ordinary nuclear character normalizations and the existence
of a separated expansion of the compact smoothing kernel. -/
structure SmoothTraces : Prop where
  source : TraceRule μ.dl w.source (rowSource m u g j)
  target : TraceRule m.U.dg w.target (rowTarget m u g j)
  expansion : ∀ f : w.target.test, ∃ D,
    Expands (rowEvaluations m u g j) D (rowKernel m u g w μ j f)

end BMSZ.Theory.GoodIntegral
