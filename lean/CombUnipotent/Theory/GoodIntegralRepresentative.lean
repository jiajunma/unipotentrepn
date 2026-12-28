import CombUnipotent.Theory.GoodIntegralOutput
import CombUnipotent.Theory.GoodPacket
import CombUnipotent.Theory.ClassPosition

/-! # Representatives in the fixed coordinates of the Howe tower -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

/-- The actual label, twist and group coordinates used in a computed cycle. -/
structure Representative (M : LiftPlan) (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs)
    (a : T.A) (v : MarkedCycle) where
  p : Paint xs
  e : Fin 2
  kind : p.kind = s
  sign : p.sign = z
  allowed : e.val < twists xs s
  predicted : ACResult.linearPre e p.cycle = v
  presents : C.Presents (FinalTwist.byBit (M.rep p) e) a
  position : Position C (M.obj p) s z
  transport : Transport (M.rep p) e (T.rep s z a)
  coordinates : transport.group = position.group

namespace Representative

theorem exists_of_presents (p : Paint xs) (e : Fin 2) (hk : p.kind = s) (hz : p.sign = z)
    (he : e.val < twists xs s) (hv : ACResult.linearPre e p.cycle = v)
    (hp : C.Presents (FinalTwist.byBit (M.rep p) e) a) :
    ∃ R : Representative M C xs s z a v, R.p = p ∧ R.e = e := by
  have q : Position C (M.obj p) s z :=
    ⟨hp.choose,(M.labels p).kind.trans hk,(M.labels p).sign.trans hz⟩
  obtain ⟨_,i,hi⟩ := q.presents.mp hp
  let τ : Presentation (FinalTwist.byBit (M.rep p) e) (T.rep s z a) := ⟨q.group,i,hi⟩
  exact ⟨⟨p,e,hk,hz,he,hv,hp,q,Transport.ofPresentation τ,Transport.ofPresentation_group τ⟩,
    rfl,rfl⟩

variable (R : Representative M C xs s z a v)

def form : Hermitian (T.rep s z a).V := R.transport.form (chain M R.p)

theorem invariant (g : T.G s z) (x y : (T.rep s z a).V) :
    R.form.B ((T.rep s z a).act g x) ((T.rep s z a).act g y) = R.form.B x y :=
  R.transport.invariant _ _ _ _

theorem continuous : Continuous (fun z : (T.rep s z a).V × (T.rep s z a).V ↦ R.form.B z.1 z.2) :=
  R.transport.continuous _

theorem definite : R.form.Definite 1 ⊤ := R.transport.positive _

include R in
theorem unitary : UnitaryLift.Unitarizable (T.rep s z a) :=
  ⟨R.form,R.continuous,R.definite,R.invariant⟩

theorem matrix (h : (M.obj R.p).G) (x y : (M.rep R.p).E) :
    R.form.B ((T.rep s z a).act (R.position.group h) (R.transport.i y)) (R.transport.i x) =
      (M.obj R.p).det h ^ R.e.val * coefficient (chain M R.p) h x y := by
  rw [← R.coordinates]
  exact R.transport.coefficient_eq _ _ _ _

end Representative

end BMSZ.Theory.GoodIntegral
