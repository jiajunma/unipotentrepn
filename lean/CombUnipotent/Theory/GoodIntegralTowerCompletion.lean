import CombUnipotent.Theory.GoodIntegralActBound
import CombUnipotent.Theory.GoodIntegralTowerHilbert

/-! # The Hilbert completion in the coordinates of the given smooth action -/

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


namespace Actual
open TowerBounds Filter Topology
variable (W : Actual u h t a Y)

abbrev embed : Y.V →ₗ[ℂ] W.R.H := W.data.embed (chain W.plan W.R.p)

theorem embed_eq (x : (W.plan.rep W.R.p).E) :
    W.embed (W.data.i x) = W.R.embed (W.R.transport.i x) := by
  let b := chain W.plan W.R.p
  change b.form.space.embed (W.data.i.symm (W.data.i x)) =
    b.form.space.embed (W.R.transport.i.symm (W.R.transport.i x))
  rw [W.data.i.symm_apply_apply,W.R.transport.i.symm_apply_apply]

theorem completed (g : S.G) (x y : Y.V) :
    Positive.coeff W.R.unitaryAction (W.embed x) (W.embed y) (W.move g) =
      W.form.B (u.pull Y g y) x := by
  obtain ⟨x,rfl⟩ := W.data.i.surjective x
  obtain ⟨y,rfl⟩ := W.data.i.surjective y
  rw [W.embed_eq,W.embed_eq,W.R.completed,W.R.matrix,W.matrix,move,det _ _ W.rows]
  rw [show W.R.e.val = t.2.val from congrArg Fin.val W.exponent]

def HilbertProducts : Prop :=
  Function.Injective W.embed ∧ Continuous W.embed ∧ DenseRange W.embed ∧
  (∀ g x y, Positive.coeff W.R.unitaryAction (W.embed x) (W.embed y) (W.move g) =
    W.form.B (u.pull Y g y) x) ∧
  ∀ (x y : W.R.H) (ε : ℝ), 0 < ε →
    ∃ F ∈ Submodule.span ℂ W.R.windows, ∃ r : ℝ, 0 ≤ r ∧
      ∀ rs : List ℝ, rs.length = S.rows.length → (∀ t ∈ rs, r ≤ t) →
        ∀ g : S.G, ‖Positive.coeff W.R.unitaryAction x y (W.move g) - F rs (W.move g)‖ < ε

theorem hilbert_products : W.HilbertProducts := by
  refine ⟨W.data.embed_injective _,W.data.embed_continuous _,W.data.embed_dense _,
    W.completed,fun x y ε he ↦ ?_⟩
  obtain ⟨F,hF,r,hr,hv⟩ := W.R.compact_integrals x y he
  exact ⟨F,hF,r,hr,fun rs hn hz g ↦ hv rs hn hz (W.move g)⟩

end Actual
end BMSZ.Theory.GoodIntegral
