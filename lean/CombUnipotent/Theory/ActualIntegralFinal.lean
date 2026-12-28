import CombUnipotent.Theory.ActualIntegralPacket
import CombUnipotent.Theory.GoodIntegralLabels
import CombUnipotent.Analysis.IntegralTenActualComputed

/-! # The optional determinant on the actual integral quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient
open Analysis (CompletedTensor Model)
open FinalTwist Orbit.MYD _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {y : T.A} {v : MarkedCycle}
variable {S A : Stage} {X : Smooth A} {x : ℕ} {t t' : Theta S X x} {e : Fin 2}
  {b c : Witness X} {I : t.Integral b} {J : t'.Integral c} {u : MarkedCycle}

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [ContinuousSMul ℂ U] [ContinuousSMul ℂ V]

namespace IntegralLabel

def signed (S : Stage) (e : Fin 2) (π : S.G →* (U →L[ℂ] U)) :=
  if e = 1 then (FinalTwist.determinant S).twist π else π

theorem signed_intertwine (e : Fin 2)
    {π : S.G →* (U →L[ℂ] U)} {τ : S.G →* (V →L[ℂ] V)}
    (i : U ≃L[ℂ] V) (hi : ∀ g x, i (π g x) = τ g (i x)) :
    ∀ g x, i (signed S e π g x) = signed S e τ g (i x) := by
  intro g x
  unfold signed
  split
  · change i ((determinant S).val g • π g x) = (determinant S).val g • τ g (i x)
    rw [map_smul,hi]
  exact hi g x

theorem on_integral (h : S.cycles.has (signed S e t.output) u) (he : t.Identifies I) :
    S.cycles.has (signed S e (t.quotient b I)) u := by
  have : IsClosed (I.matrix.form.ker : Set (CompletedTensor X.E (Model t.l))) :=
    Analysis.Pairing.closed_kernel I.matrix.continuous_form
  obtain ⟨i,_,hi⟩ := he
  exact Associated.via h i (signed_intertwine e i hi)

theorem on_other (h : S.cycles.has (signed S e (t.quotient b I)) u)
    {i : Model t.l ≃L[ℂ] Model t'.l} (he : IntegralChange.IntegralMatches i I J) :
    S.cycles.has (signed S e (t'.quotient c J)) u := by
  have : IsClosed (J.matrix.form.ker : Set (CompletedTensor X.E (Model t'.l))) :=
    Analysis.Pairing.closed_kernel J.matrix.continuous_form
  obtain ⟨j,_,hj⟩ := he
  exact Associated.via h j (signed_intertwine e j hj)

section
variable {p : Paint xs}

theorem prediction (h : GoodIntegral.Matched M C s z y v p e) :
    ACResult.linearPre e p.cycle = v := by
  obtain ⟨R,rfl,rfl⟩ := h
  exact R.predicted

theorem has (h : GoodIntegral.Matched M C s z y v p e) (d : CharacterLaw (M.obj p)) :
    C.ac xs s z y = v ∧ (M.obj p).cycles.has (signed (M.obj p) e (M.rep p).π) v := by
  obtain ⟨R,hh,hk⟩ := h
  subst p e
  have k : R.e.val < twists xs R.p.kind := by rw [R.kind];exact R.allowed
  have ha := M.cycle R.p R.e k d
  rw [R.predicted] at ha
  have he := (R.presents.has ha).read
  rw [(M.labels R.p).rows,(M.labels R.p).kind,(M.labels R.p).sign,R.kind,R.sign] at he
  refine ⟨he,?_⟩
  unfold signed
  split
  · rename_i h₁
    rw [h₁,FinalTwist.one] at ha
    exact ha
  rename_i h₀
  have : R.e = 0 := by omega
  rw [this,FinalTwist.zero] at ha
  exact ha

end

variable {p : Paint (x :: xs)}
  (h : GoodIntegral.Matched M C s z y v p e)
  (d : CharacterLaw (M.obj p)) (a : (M.obj p).toClassicalGroup.CoverData)
  (ha : (M.obj p).cycles = lines a (SquareRoot.orbit p))

include h d ha in
theorem quotient (w : Witness (M.rep p.tail)) (I : (M.next p).Integral w) :
    FamilyBounds.Realized a (SquareRoot.orbit p)
      (signed (M.obj p) e ((M.next p).quotient w I)) (C.ac (x :: xs) s z y) := by
  obtain ⟨eq,hv⟩ := has h d
  rw [M.recursion] at hv
  have hc := on_integral (t := M.next p) hv ((M.integral p w).2 I)
  rw [ha] at hc
  rw [eq]
  exact FamilyBounds.realized _ hc

include h d ha in
theorem chart_quotient
    {q : Theta (M.obj p) (M.rep p.tail) x}
    {w u : Witness (M.rep p.tail)} {I : (M.next p).Integral w} {J : q.Integral u}
    {i : Model (M.next p).l ≃L[ℂ] Model q.l}
    (hi : IntegralChange.IntegralMatches i I J) :
    FamilyBounds.Realized a (SquareRoot.orbit p)
      (signed (M.obj p) e (q.quotient u J)) (C.ac (x :: xs) s z y) := by
  obtain ⟨eq,hv⟩ := has h d
  rw [M.recursion] at hv
  have hc := on_integral (t := M.next p) hv ((M.integral p w).2 I)
  have hx := on_other (e := e) hc hi
  rw [ha] at hx
  rw [eq]
  exact FamilyBounds.realized _ hx

end IntegralLabel

end BMSZ.Theory
