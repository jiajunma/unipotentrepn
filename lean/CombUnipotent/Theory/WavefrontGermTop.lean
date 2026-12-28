import CombUnipotent.Theory.WavefrontGermFull

/-! # The projected A.3 identity on the actual character problem -/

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

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)
    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (w : TraceTests u)

theorem row_top (ho : (rowCharacter m u g f r n a e w).Ordinary)
    (hf : (rowCharacter m u g f r n a e w).p.Formula) :
    WavefrontEquation (characterProblem m u g f r n a e) := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have h := ranges u Q.setup
  exact (rowCharacter m u g f r n a e w).equation h.1 (middle_dimension u Q.setup) h.2
    hf (fun j ↦ ⟨j,rfl⟩) ho

end BMSZ.Theory.GoodIntegral
