import CombUnipotent.Theory.GoodIntegralCoordinates

/-! # A fixed action and its presentation by the painted quotient -/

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

def Transport.trans {A : Stage} {X : Smooth A} {e : Fin 2}
    {G : Type} [Group G] {Y Z : Action G} (D : Transport X e Y) (m : Action.Match Y Z) :
    Transport X e Z where
  group := D.group
  i := D.i.trans (GoodTower.equivalence m)
  action g x := by
    simp only [ContinuousLinearEquiv.trans_apply,← GoodTower.intertwines,D.action,map_smul]

variable {S : Stage} {u : Position C S s z} {h : OrbitInput S.rows (root s)}
  {t : Labels S.rows s z} {Y : Action (T.G s z)}

/-- A complete witness for the given action. The tower presentation
uses the chart of the specified input real form. -/
structure Actual (u : Position C S s z) (h : OrbitInput S.rows (root s))
    (t : Labels S.rows s z) (a : T.A) (Y : Action (T.G s z)) where
  plan : LiftPlan
  R : Representative plan C S.rows s z a (C.ac S.rows s z a)
  paint : R.p = source h z t
  exponent : R.e = twist z t
  cycle : C.ac S.rows s z a = GoodPacket.prediction h z t
  iso : Action.Match (T.rep s z a) Y

namespace Actual

theorem of_label (u : Position C S s z) (h : OrbitInput S.rows (root s))
    (g : GoodPacket M C) (t : Labels S.rows s z)
    (m : Action.Match (T.rep s z (g.lift h z t).val) Y) :
    Nonempty (Actual u h t (g.lift h z t).val Y) := by
  obtain ⟨R,hp,he⟩ := at_cycle g h z t
  exact ⟨M,R,hp,he,(g.theorem_3_16_a h z t).cycle,m⟩

variable (W : Actual u h t a Y)

abbrev data : Transport (W.plan.rep W.R.p) W.R.e Y := W.R.transport.trans W.iso

def form : Hermitian Y.V := W.data.form (chain W.plan W.R.p)

theorem invariant (g : T.G s z) (x y : Y.V) :
    W.form.B (Y.act g x) (Y.act g y) = W.form.B x y :=
  W.data.invariant _ _ _ _

theorem continuous : Continuous (fun p : Y.V × Y.V ↦ W.form.B p.1 p.2) :=
  W.data.continuous _

theorem definite : W.form.Definite 1 ⊤ := W.data.positive _

include W in
theorem unitary : UnitaryLift.Unitarizable Y := ⟨W.form,W.continuous,W.definite,W.invariant⟩

theorem rows : S.rows = (W.plan.obj W.R.p).rows := (W.plan.labels W.R.p).rows.symm

abbrev move := transition u W.R.position

theorem group (g : S.G) : W.data.group (W.move g) = u.group g := by
  change W.R.transport.group _ = _
  rw [W.R.coordinates,move,transition_eq]

theorem matrix (g : S.G) (x y : (W.plan.rep W.R.p).E) :
    W.form.B (u.pull Y g (W.data.i y)) (W.data.i x) = S.det g ^ t.2.val *
      coefficient (chain W.plan W.R.p) (W.move g) x y := by
  have he := W.data.coefficient_eq (chain W.plan W.R.p) (W.move g) x y
  rw [W.group,move,det _ _ W.rows] at he
  rw [← show W.R.e.val = t.2.val from congrArg Fin.val W.exponent]
  exact he

end Actual

end BMSZ.Theory.GoodIntegral
