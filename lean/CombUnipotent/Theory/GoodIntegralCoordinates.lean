import CombUnipotent.Theory.GoodIntegralGram
import CombUnipotent.Theory.GoodParabolicApplication

/-! # Coincidence of the two coordinate systems at a fixed real group -/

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

variable {S A : Stage} (u : Position C S s z) (w : Position C A s z)

/-- Both charts use a single real group, and their transition even
preserves the specified normalization of the Haar measure. -/
def transition : S.G ≃* A.G := u.group.trans w.group.symm

theorem transition_eq (g : S.G) : w.group (transition u w g) = u.group g :=
  w.group.apply_symm_apply _

include u w in
theorem same (hr : S.rows = A.rows) : background S = background A :=
  C.fixed u.valid w.valid hr (u.kind.trans w.kind.symm) (u.sign.trans w.sign.symm)

include u in
theorem unmarked : Position C (background S) s z := ⟨u.valid,u.kind,u.sign⟩

theorem unmarked_group : (unmarked u).group = u.group := by
  obtain ⟨_,rfl,rfl⟩ := u
  rfl

/-- Reduce comparisons on classical groups to a statement on the diagonal. -/
theorem diagonal
    (P : ∀ S A : ClassicalGroup, (S.G ≃* A.G) → Prop)
    (h : ∀ S, P S S (MulEquiv.refl _)) (hr : S.rows = A.rows) :
    P S.toClassicalGroup A.toClassicalGroup (transition u w) := by
  have k : transition u w = transition (unmarked u) (unmarked w) := by
    unfold transition
    rw [unmarked_group,unmarked_group]
  rw [k]
  have aux {S A : Stage} (u : Position C S s z) (w : Position C A s z) (he : S = A) :
      P S.toClassicalGroup A.toClassicalGroup (transition u w) := by
    subst A
    have eq : transition u w = MulEquiv.refl _ :=
      MulEquiv.ext (fun g ↦ u.group.symm_apply_apply g)
    rw [eq]
    exact h _
  exact aux (unmarked u) (unmarked w) (same u w hr)

theorem haar (hr : S.rows = A.rows) :
    Measure.map (transition u w) S.dg = A.dg := by
  apply diagonal u w (fun S A e ↦ Measure.map e S.dg = A.dg) _ hr
  intro S
  exact Measure.map_id

theorem coordinate_homeomorphism (hr : S.rows = A.rows) :
    Continuous (transition u w) ∧ Continuous (transition u w).symm := by
  apply diagonal u w (fun _ _ e ↦ Continuous e ∧ Continuous e.symm) _ hr
  exact fun _ ↦ ⟨continuous_id,continuous_id⟩

theorem det (hr : S.rows = A.rows) (g : S.G) :
    A.det (transition u w g) = S.det g :=
  diagonal u w (fun S A e ↦ ∀ h : S.G,
    LinearMap.det (A.native.defining.data.rep (e h)).val.toLinearMap =
      LinearMap.det (S.native.defining.data.rep h).val.toLinearMap)
    (fun _ _ ↦ rfl) hr g

include u w in
theorem order_eq (hr : S.rows = A.rows) : S.order = A.order := by
  change (background S).order = (background A).order
  exact congrArg Stage.order (same u w hr)

end BMSZ.Theory.GoodIntegral
