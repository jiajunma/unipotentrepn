import CombUnipotent.Theory.GoodIntegralAct

/-! # The prescribed group, Cartan growth and Haar normalization -/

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

/-- A majorant on the concrete classical group, independent of the vectors. -/
def Controlled (A : ClassicalGroup) (V : Type) [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (d : ℝ) (F : A.G → V → V → ℂ) : Prop :=
  ∃ (U : Coord A.sig.rank → ℝ) (r q : Seminorm ℂ V), Continuous r ∧ Continuous q ∧
    IsBounded A.sig.kind.mult d A.native.profile U ∧
      ∀ g x y, ‖F g x y‖ ≤ r y * q x * U (A.native.coord g)

theorem controlled {A : Stage} (p : Position C S s z) (q : Position C A s z)
    (hr : S.rows = A.rows) {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (F : A.G → V → V → ℂ)
    (hF : Controlled A.toClassicalGroup V A.order F) :
    Controlled S.toClassicalGroup V S.order (F ∘ transition p q) := by
  rw [order_eq p q hr]
  exact diagonal p q (fun U R e ↦ ∀ f, Controlled R V A.order f →
    Controlled U V A.order (f ∘ e)) (fun _ _ h ↦ h) hr F hF

namespace Actual
variable (W : Actual u h t a Y)

theorem growth :
    Controlled S.toClassicalGroup Y.V S.order
      (fun g x y ↦ W.form.B (u.pull Y g y) x) := by
  let F := fun g x y ↦ W.form.B (Y.act (W.data.group g) y) x
  have hb := controlled u W.R.position W.rows F (W.data.growth (chain W.plan W.R.p))
  have he : F ∘ W.move = fun g x y ↦ W.form.B (u.pull Y g y) x := by
    funext g x y
    dsimp only [Function.comp_apply,F]
    rw [W.group]
    rfl
  rw [← he]
  exact hb

theorem normalization : Measure.map W.move S.dg = (W.plan.obj W.R.p).dg :=
  haar _ _ W.rows

theorem prescribed (g : S.G) (x y : (W.plan.rep W.R.p).E) {f : (W.plan.obj W.R.p).G → ℂ}
    (hf : Expansion W.plan W.R.p x y f) :
    W.form.B (u.pull Y g (W.data.i y)) (W.data.i x) = S.det g ^ t.2.val * f (W.move g) := by
  rw [W.matrix,hf.sound.2.2]

theorem positive : ∃ x f, Expansion W.plan W.R.p x x f ∧ 0 < (f 1).re ∧
    0 < (W.form.B (W.data.i x) (W.data.i x)).re := by
  obtain ⟨x,hx,hn⟩ := nonzero W.plan W.R.p
  have hp := (chain W.plan W.R.p).form.positive x hn
  refine ⟨x,_,expansion _ _ hx hx,?_,?_⟩
  · rw [coefficient,map_one]
    exact hp
  · rw [form,W.data.form_apply]
    exact hp

end Actual

end BMSZ.Theory.GoodIntegral
