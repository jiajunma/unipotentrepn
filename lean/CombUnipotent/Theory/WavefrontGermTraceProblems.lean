import CombUnipotent.Theory.WavefrontGermTraceScope
import CombUnipotent.Theory.WavefrontGermActualFormula

/-! # Trace and kernel requests determined by an actual parameter -/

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

def sourceProblem : NuclearModel where
  G := Levi u
  μ := μ.dl
  D := w.source
  π := rowSource m u g j

def targetProblem : NuclearModel where
  G := m.U.G
  μ := m.U.dg
  D := w.target
  π := rowTarget m u g j

def kernelProblem : KernelProblem where
  K := m.U.native.K
  E := g.choose.E
  Y := (ChosenAction m u g j).X
  I := w.target.test
  R := rowEvaluations m u g j
  W := rowKernel m u g w μ j

theorem traces_iff : SmoothTraces m u g w μ j ↔
    (sourceProblem m u g w μ j).Valid ∧
    (targetProblem m u g w j).Valid ∧
    (kernelProblem m u g w μ j).Expanded :=
  ⟨fun a ↦ ⟨a.source,a.target,a.expansion⟩,fun a ↦ ⟨a.1,a.2.1,a.2.2⟩⟩

end BMSZ.Theory.GoodIntegral
