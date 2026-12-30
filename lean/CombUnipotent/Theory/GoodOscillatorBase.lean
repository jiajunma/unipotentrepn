import CombUnipotent.Theory.GoodOscillatorRegistration
import CombUnipotent.Theory.GoodParabolicChart

/-! # The parabolic base from the group model with no oscillator action as input -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

/-- The doubled oscillator family, before any differential action or
associated-cycle test is selected. -/
structure Row (W : Tensors T) (b : GoodTower.Coordinates C L)
    (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim) where
  U : ClassicalGroup
  R : ClassicalGroup
  Z : FamilyBounds.Weak.Diagrams (L.obj p.tail).toClassicalGroup U R (L.obj p).sig.kind
    (p.program (L.labels p) (L.labels p.tail) hd).orbit (L.obj p.tail).signs
    (picked (p.program (L.labels p) (L.labels p.tail) hd))
  same : Z.S (picked (p.program (L.labels p) (L.labels p.tail) hd)) =
    (L.obj p).toClassicalGroup
  oscillator : W.Realization (b.out p) (b.src p) (place Z.family _ same).Ω

namespace Row

variable (m : Row W b p hd) (v : ModelAt (L.obj p)) (w : ModelAt (L.obj p.tail))
    (hc : w.HarishChandra (L.obj p.tail).center)

def derived : OscillatorAction (L.obj p) (L.obj p.tail) (place m.Z.family _ m.same) :=
  rowAction (L.labels p) (L.labels p.tail) hd m.Z.family m.same v w hc

def Scoped (D : LocalData) (c : d.ContinuousNeg) : Prop :=
  orbitFrame v ∈ D.orbitFrames (L.obj p) ∧
  ∀ X : Smooth (L.obj p.tail), Series p.tail X →
    frame (L.labels p) (L.labels p.tail) hd m.Z.family m.same m.Z.tests
      (d.last c (L.labels p) (b.out p)) X (m.derived v w hc) (orbitFrame v) ∈ D.adaptedLifts _

def base (h : m.Scoped v w hc D c) : GoodParabolic.Base D W b c p hd where
  U := m.U
  R := m.R
  Z := m.Z
  same := m.same
  oscillator := m.oscillator
  action := m.derived v w hc
  tests := orbitFrame v
  registered := h.1
  scope := h.2

def ofBase (q : GoodParabolic.Base D W b c p hd) : Row W b p hd :=
  ⟨q.U,q.R,q.Z,q.same,q.oscillator⟩

theorem ofBase_scoped (q : GoodParabolic.Base D W b c p hd) :
    (ofBase q).Scoped v w hc D c := by
  unfold Scoped
  rw [tests_unique (orbitFrame v) q.tests,
    action_unique _ ((ofBase q).derived v w hc) q.action]
  exact ⟨q.registered,q.scope⟩

theorem recovered (q : GoodParabolic.Base D W b c p hd) :
    (ofBase q).base v w hc (ofBase_scoped v w hc q) = q := by
  cases q with
  | mk U R Z same osc act test reg scope =>
    let y : Row W b p hd := ⟨U,R,Z,same,osc⟩
    have he : y.derived v w hc = act := action_unique _ _ _
    have ht : orbitFrame v = test := tests_unique _ _
    subst act
    subst test
    rfl

end Row

end BMSZ.Theory.GoodOscillator
