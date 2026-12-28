import CombUnipotent.Theory.GoodIntegralHilbert

/-! # Dense span and strong continuity in the integral completion -/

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
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

namespace Representative

variable (R : Representative M C xs s z a v)

abbrev H := (chain M R.p).form.space.H

abbrev unitaryAction : Positive.Action (M.obj R.p).G R.H :=
  (R.transport.bridge (chain M R.p)).act

abbrev embed : (T.rep s z a).V →ₗ[ℂ] R.H := R.transport.embed (chain M R.p)

theorem strong (x : R.H) : Continuous (fun g ↦ R.unitaryAction g x) :=
  (R.transport.bridge _).strong x

theorem injective : Function.Injective R.embed := R.transport.embed_injective _

theorem equivariant (g : (M.obj R.p).G) (x : (T.rep s z a).V) :
    R.unitaryAction g (R.embed x) = R.embed ((T.rep s z a).act (R.position.group g) x) := by
  rw [← R.coordinates]
  exact R.transport.act _ g x

theorem completed (g : (M.obj R.p).G) (x y : (T.rep s z a).V) :
    Positive.coeff R.unitaryAction (R.embed x) (R.embed y) g =
      R.form.B ((T.rep s z a).act (R.position.group g) y) x := by
  rw [← R.coordinates]
  exact R.transport.completion _ g x y

def tests : Set R.H :=
  {u | ∃ x, Elementary M R.p x ∧ R.embed (R.transport.i x) = u}

theorem dense : Dense (Submodule.span ℂ R.tests : Set R.H) := by
  let W := (Submodule.span ℂ R.tests).topologicalClosure
  have hc : IsClosed (W : Set R.H) := Submodule.isClosed_topologicalClosure _
  rw [Submodule.dense_iff_topologicalClosure_eq_top,eq_top_iff]
  intro x _
  refine (R.transport.embed_dense (chain M R.p)).induction ?_ hc x
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,rfl⟩ := R.transport.i.surjective x
  refine extend M R.p (fun v ↦ R.embed (R.transport.i v) ∈ W) ?_ ?_ ?_ u
  · exact hc.preimage ((R.transport.embed_continuous _).comp R.transport.i.continuous)
  · intro v hv
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v,hv,rfl⟩)
  · intro v w hv hw
    rw [map_add,map_add]
    exact W.add_mem hv hw

end Representative

end BMSZ.Theory.GoodIntegral
