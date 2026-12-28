import CombUnipotent.Theory.GoodIntegralActBound

/-! # The fixed representative and all equivalent actions in the same coordinates -/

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

/-- One plan and one packet supply every label. -/
def Gives (C : Charts T) (h : OrbitInput xs (root s)) (z : Signs)
    (L : Labels xs s z → T.A) : Prop :=
  ∃ (M : LiftPlan) (g : GoodPacket M C), ∀ t, (g.lift h z t).val = L t

namespace Gives
variable (L : Labels S.rows s z → T.A) (q : Gives C h z L) (u : Position C S s z)

include q

theorem transport (m : Action.Match (T.rep s z (L t)) Y) :
    Nonempty (Actual u h t (L t) Y) := by
  obtain ⟨M,g,e⟩ := q
  rw [← e t] at m ⊢
  exact Actual.of_label u h g t m

theorem representative (t : Labels S.rows s z) :
    Nonempty (Actual u h t (L t) (T.rep s z (L t))) :=
  q.transport L u ⟨ContinuousLinearMap.id ℂ _,fun _ _ ↦ rfl,
    Topology.IsEmbedding.id,Function.surjective_id⟩

theorem realizes {P : Action (T.G s z) → Prop}
    (hm : ∀ t, P (T.rep s z (L t)))
    (hb : Function.Bijective (fun t ↦ Quotient.mk (Paper.iso P)
      ⟨T.rep s z (L t),hm t⟩)) (hy : P Y) :
    ∃! t : Labels S.rows s z, Nonempty (Actual u h t (L t) Y) := by
  obtain ⟨t,ht⟩ := hb.surjective (Quotient.mk (Paper.iso P) ⟨Y,hy⟩)
  have e : Nonempty (Action.Match (T.rep s z (L t)) Y) := Quotient.exact ht
  refine ⟨t,q.transport L u e.some,?_⟩
  rintro b ⟨v⟩
  apply hb.injective
  exact Eq.trans (Quotient.sound (s := Paper.iso P)
    (a := ⟨T.rep s z (L b),hm b⟩) (b := ⟨Y,hy⟩) ⟨v.iso⟩) ht.symm

end Gives

end BMSZ.Theory.GoodIntegral
