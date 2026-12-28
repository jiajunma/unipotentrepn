import CombUnipotent.Theory.WavefrontColumnModel
import CombUnipotent.Theory.WavefrontColumnGenerated
import CombUnipotent.Theory.WavefrontColumnBounded
import CombUnipotent.Theory.WavefrontColumnExtend

/-! # Single-group character registrations for the actual topological models -/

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
open WavefrontRow.Incidence.Germs.Column

def sourceCharacter : CharacterModel :=
  @CharacterModel.mk (sourceProblem m u g w μ j) (inferInstanceAs (TopologicalSpace (Levi u)))

def targetCharacter : CharacterModel :=
  @CharacterModel.mk (targetProblem m u g w j) (inferInstanceAs (TopologicalSpace m.U.G))

theorem source_valid : (sourceCharacter m u g w μ j).Valid ↔
    Regular μ.dl w.source (rowSource m u g j) ∧ FiniteRule μ.dl w.source (rowSource m u g j) :=
  Iff.rfl

theorem target_valid : (targetCharacter m u g w j).Valid ↔
    Regular m.U.dg w.target (rowTarget m u g j) ∧ FiniteRule m.U.dg w.target (rowTarget m u g j) :=
  Iff.rfl

end BMSZ.Theory.GoodIntegral
