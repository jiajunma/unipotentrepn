import CombUnipotent.Theory.PacketCharts

/-! # Theorem 5.1 supplies the cycles used in ordinary exhaustion -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist _root_.ILS
variable {T : Tower} {C : Charts T} {S : Stage} {X : Smooth S}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

namespace Charts

/-- All assertions used in passing from the analytic proof to the packet. -/
structure Entry (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs)
    (a : T.A) (v : MarkedCycle) : Prop where
  belongs : C.Belongs xs s z a
  unitary : UnitaryLift.Unitarizable (T.rep s z a)
  cycle : C.ac xs s z a = v

theorem Presents.entry (hi : C.Presents X a) (hx : Special X) (hu : Unitary X)
    (hc : S.cycles.has X.π v) : C.Entry S.rows S.sig.kind S.signs a v :=
  ⟨⟨S,X,rfl,rfl,rfl,hi,hx⟩,hi.unitary hu,(hi.has hc).read⟩

theorem entry {M : LiftPlan} {p : Paint xs} (e : Fin 2)
    (hi : C.Presents (byBit (M.rep p) e) a)
    (hc : (M.obj p).cycles.has (byBit (M.rep p) e).π v) :
    C.Entry xs p.kind p.sign a v := by
  obtain ⟨hs,hu⟩ := M.output p e
  have h := hi.entry hs hu hc
  rw [(M.labels p).rows,(M.labels p).kind,(M.labels p).sign] at h
  exact h

theorem fromSeries {M : LiftPlan} {p : Paint xs} (hi : C.Presents (M.rep p) a) :
    C.Entry xs p.kind p.sign a p.cycle :=
  entry (M := M) (p := p) 0 (by rw [zero];exact hi) (by
    rw [zero]; exact (M.series p).theorem_10_9.2.1)

end Charts

def ordinaryPaint (p : Node xs) : Paint xs := .plain p.t p.w p.valid p.mem

theorem ordinary_cycle (p : Node xs) (e : Fin 2) :
    ACResult.linearPre e (ordinaryPaint p).cycle = p.cycle e :=
  (ACResult.realize_pre (p.t.cycle p.w) e).symm

theorem ordinary_tail {x : ℕ} (p : Node (x :: xs)) :
    (ordinaryPaint p).tail = ordinaryPaint p.source := rfl

/-- The change of models for the same full lift and the same determinant.
The last field concerns character functoriality of associated cycles on
the whole bounded category, before any particular cycle is computed. -/
structure OrdinarySeries (M : LiftPlan) (C : Charts T) (r : Recursion T) : Prop where
  models : ∀ {ys : DualPart} (p : Node ys), C.Presents (M.rep (ordinaryPaint p)) (r.rep p)
  determinant : ∀ {R : Stage} {Y : Smooth R} {b : T.A}, OrthogonalSign R →
    C.Presents Y b → C.Presents (twist Y) (r.det R.sig.kind R.signs 1 b)
  characters : ∀ {R : Stage}, background R ∈ C.models → CharacterLaw R

namespace OrdinarySeries
variable {M : LiftPlan} {r : Recursion T} (m : OrdinarySeries M C r)

include m in
theorem theorem_5_1 (p : Node xs) :
    C.Entry xs p.kind p.sign (r.rep p) (p.cycle 0) := by
  have h := Charts.fromSeries (m.models p)
  rw [← ordinary_cycle]
  exact h

include m in
theorem presents (p : Node xs) (e : Fin 2) (he : e.val < twists xs p.kind) :
    C.Presents (byBit (M.rep (ordinaryPaint p)) e) (r.det p.kind p.sign e (r.rep p)) := by
  have H := M.labels (ordinaryPaint p)
  by_cases h : e = 1
  · subst e
    rw [one]
    have ho : OrthogonalSign (M.obj (ordinaryPaint p)) := by
      rw [OrthogonalSign,H.kind]
      change p.kind = .B ∨ p.kind = .D
      unfold twists at he
      split at he
      · exact Or.imp_right And.left ‹_›
      · contradiction
    have ht := m.determinant ho (m.models p)
    rw [H.kind,H.sign] at ht
    exact ht
  · have h0 : e = 0 := by omega
    subst e
    rw [zero,r.trivial]
    exact m.models p

include m in
theorem entry (p : Node xs) (e : Fin 2) (he : e.val < twists xs p.kind) :
    C.Entry xs p.kind p.sign (r.det p.kind p.sign e (r.rep p)) (p.cycle e) := by
  refine Charts.entry (M := M) (p := ordinaryPaint p) e (m.presents p e he) ?_
  rw [← ordinary_cycle]
  exact M.cycle _ e he (m.characters (m.models p).choose)

include m in
theorem cycles : r.Cycles C.ac where
  irr p := (m.theorem_5_1 p).belongs.irr
  cycle p e he := (m.entry p e he).cycle

end OrdinarySeries

end BMSZ.Theory
