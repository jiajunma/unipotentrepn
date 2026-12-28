import CombUnipotent.Theory.WavefrontGermParabolic
import CombUnipotent.Theory.GoodIntegralCharacterFamily

/-! # The two actions on a strict-predecessor row -/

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

/-- This is the descent of the actual source action with the linear
character on the entire block stabilizing both null spaces. -/
def rowSource (j : {ψ // u.frame.native.Natural ψ}) : Action (Levi u) := by
  let : UniformSpace g.choose.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup g.choose.E := isUniformAddGroup_of_addCommGroup
  exact inducing u (E := g.choose.E) g.choose.π j.val
    g.choose_spec.series.theorem_10_9.1.genuine j.prop

def rowTarget (j : {ψ // u.frame.native.Natural ψ}) : Action m.U.G :=
  sectionAction (ChosenAction m u g j)

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)
    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (w : TraceTests u)

/-- All parameters, both actions and the parabolic are fixed before
any trace or leading-term assumption. -/
def rowCharacter : ScopedCharacter where
  J := characterProblem m u g f r n a e
  L := Levi u
  G := m.U.G
  p := w.parabolic u (rowSource m u g) (rowTarget m u g)
  π := rowSource m u g
  ρ := rowTarget m u g

end BMSZ.Theory.GoodIntegral
