import CombUnipotent.Theory.GoodIntegralPlan
import CombUnipotent.Theory.GoodIntegralTowerAction
import CombUnipotent.Theory.GoodIntegralTowerCompletion

/-! # One invariant form on the prescribed action with its integral expansion -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}
variable {S : Stage} {u : Position C S s z} {h : OrbitInput S.rows (root s)}
  {t : Labels S.rows s z} {Y : Action (T.G s z)}

/-- All conclusions refer to the same form on the given action.
Its arguments are in the original group coordinates, including the
implicit real-form index and the determinant in the defining space. -/
structure Computed (W : Actual u h t a Y) : Prop where
  continuous : Continuous (fun z : Y.V × Y.V ↦ W.form.B z.1 z.2)
  positive : W.form.Definite 1 ⊤
  invariant : ∀ g x y, W.form.B (Y.act g x) (Y.act g y) = W.form.B x y
  haar : Measure.map W.move S.dg = (W.plan.obj W.R.p).dg
  homeomorphism : Continuous W.move ∧ Continuous W.move.symm
  growth : Controlled S.toClassicalGroup Y.V S.order (fun g x y ↦ W.form.B (u.pull Y g y) x)
  coefficient : ∀ g x y f, Expansion W.plan W.R.p x y f →
    W.form.B (u.pull Y g (W.data.i y)) (W.data.i x) = S.det g ^ t.2.val * f (W.move g)
  products : W.Products
  hilbert : W.HilbertProducts
  test : ∃ x f, Expansion W.plan W.R.p x x f ∧ 0 < (f 1).re ∧
    0 < (W.form.B (W.data.i x) (W.data.i x)).re

theorem Actual.computed (W : Actual u h t a Y) : Computed W :=
  ⟨W.continuous,W.definite,W.invariant,W.normalization,
    coordinate_homeomorphism u W.R.position W.rows,W.growth,
    fun g x y _ ↦ W.prescribed g x y,W.products,W.hilbert_products,W.positive⟩

theorem unique_computed (L : Labels S.rows s z → T.A)
    (hs : ∃! t, Nonempty (Actual u h t (L t) Y)) :
    ∃! t, ∃ W : Actual u h t (L t) Y, Computed W := by
  obtain ⟨t,⟨W⟩,hu⟩ := hs
  exact ⟨t,⟨W,W.computed⟩,fun b h ↦ hu b ⟨h.choose⟩⟩

end BMSZ.Theory.GoodIntegral
