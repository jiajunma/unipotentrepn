import CombUnipotent.Theory.GoodIntegralFamilyPointSources

/-! # Availability of the strict predecessor on the fixed tower -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

/-- Availability asks only for the preceding painting. -/
abbrev HasPrefix (_m : GoodParabolic.Base D W b c p hd) : Prop :=
  ∃ X, Prefix W C L p.tail X

abbrev ChosenAction (g : HasPrefix m) :=
  sectionAt m u g.choose_spec

theorem chosen_vector (g : HasPrefix m) (j : {ψ // u.frame.native.Natural ψ}) :
    Nonempty (VectorSection u j.val g.choose.π (ChosenAction m u g j)) :=
  sectionAt_vector m u g.choose_spec j

end BMSZ.Theory.GoodIntegral
