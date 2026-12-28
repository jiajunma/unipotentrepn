import CombUnipotent.Theory.WavefrontColumnCharacterModels

/-! # The parabolic identity for an arbitrary smooth compactly supported test -/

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

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_open ClassicalGroup.dk_finite

set_option maxHeartbeats 1900000 in
theorem row_regular (r : NativeFiltration m u g) (test : TestConvention m.U.dk w.target)
    (hs : (sourceCharacter m u g w μ j).Valid) (ht : (targetCharacter m u g w j).Valid)
    (f : w.target.test) :
    w.target.trace (rowTarget m u g j) f =
      w.source.trace (rowSource m u g j) (w.constant u f) := by
  obtain ⟨rs,ts⟩ := (source_valid m u g w μ j).mp hs
  obtain ⟨rt,tt⟩ := (target_valid m u g w j).mp ht
  have bs := constant_order u w (Column.Regular.bound _ _ _ rs)
  have bt := Column.Regular.bound _ _ _ rt
  apply sub_eq_zero.mp
  apply Column.extend m.U.dk test w.cont w.compact (bt.sub bs) _ f
  intro a ha
  exact sub_eq_zero.mpr (filtered_bifinite m u g w μ j r ts tt a (test.1 a) ha)

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)
    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

theorem regular_formula (test : TestConvention m.U.dk w.target)
    (h : ∀ j, (sourceCharacter m u g w μ j).Valid ∧ (targetCharacter m u g w j).Valid) :
    (rowCharacter m u g f r n a e w).p.Formula :=
  (w.formula_iff u (rowSource m u g) (rowTarget m u g)).mpr
    (fun j ↦ row_regular m u g w μ j f test (h j).1 (h j).2)

end BMSZ.Theory.GoodIntegral
