import CombUnipotent.Theory.PacketDet

/-! # Building the six recursive series from individual row data -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

/-- One fixed realization of the signatures and the nilpotent parameters.
This includes no representations. -/
structure Stages where
  obj : ∀ {xs : DualPart}, Paint xs → Stage
  labels : ∀ {xs : DualPart} (p : Paint xs), p.Realizes (obj p)

/-- The eligible oscillator models, before any comparison with a packet. -/
abbrev LiftScope := ∀ {S A : Stage} {x : ℕ} {X : Smooth A}, Theta S X x → Prop

/-- An actual initial segment of the recursion on the prescribed groups.
The extra condition is tested only where a doubled family is used. -/
def Stages.History (L : Stages) (ok : LiftScope) :
    {ys : DualPart} → (p : Paint ys) → Smooth (L.obj p) → Prop
  | [], p, X => Series p X
  | x :: _, p, X =>
      Series p X ∧ ∃ (Y : Smooth (L.obj p.tail)) (t : Theta (L.obj p) Y x),
        L.History ok p.tail Y ∧ t.Characters p ∧ (2 ≤ (L.obj p).sig.dim → ok t) ∧ X = t.rep

theorem Stages.History.series {L : Stages} {ok : LiftScope} {xs : DualPart}
    {p : Paint xs} {X : Smooth (L.obj p)} (h : L.History ok p X) : Series p X := by
  cases xs with
  | nil => rwa [Stages.History] at h
  | cons x xs => rw [Stages.History] at h; exact h.1

/-- At a nonempty row the source has already been constructed in the
same stages and scope. The output remains the selected full quotient. -/
structure LiftPlan extends Stages where
  seed : ∀ p : Paint [], ∃ X : Smooth (obj p), Nonempty (Origin (obj p)) ∧
    ∃ L : Line X, L.Correct
  scope : LiftScope
  step : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
    (X : Smooth (obj p.tail)), toStages.History scope p.tail X →
    {T : Theta (obj p) X x // T.RowData (labels p) (labels p.tail) ∧
      (2 ≤ (obj p).sig.dim → scope T)}

namespace LiftPlan

/-- In particular the entire series may be used when there are no
extra restrictions on the earlier oscillators. -/
def ofSeries (L : Stages)
    (seed : ∀ p : Paint [], ∃ X : Smooth (L.obj p), Nonempty (Origin (L.obj p)) ∧
      ∃ v : Line X, v.Correct)
    (step : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
      (X : Smooth (L.obj p.tail)), Series p.tail X →
      {T : Theta (L.obj p) X x // T.RowData (L.labels p) (L.labels p.tail)}) : LiftPlan where
  toStages := L
  seed := seed
  scope _ := True
  step p X h := ⟨(step p X h.series).val,(step p X h.series).property,fun _ ↦ trivial⟩

variable (M : LiftPlan) {xs : DualPart} {x : ℕ}

/-- The seed and each full quotient are chosen only from local data. -/
def build : {ys : DualPart} → (p : Paint ys) →
    {X : Smooth (M.obj p) // M.toStages.History M.scope p X}
  | [], p => by
    let X := (M.seed p).choose
    let h := (M.seed p).choose_spec
    exact ⟨X,by rw [Stages.History]; exact .empty (M.labels p) h.1.some h.2.choose h.2.choose_spec⟩
  | _ :: _, p => by
    let a := build p.tail
    let t := M.step p a.val a.property
    refine ⟨t.val.rep,?_⟩
    rw [Stages.History]
    exact ⟨.next (M.labels p) (M.labels p.tail) t.val t.property.1 a.property.series,
      a.val,t.val,a.property,t.property.1.characters,t.property.2,rfl⟩

def rep (p : Paint xs) : Smooth (M.obj p) := (M.build p).val

theorem history (p : Paint xs) : M.toStages.History M.scope p (M.rep p) :=
  (M.build p).property

theorem series (p : Paint xs) : Series p (M.rep p) := (M.history p).series

theorem result (p : Paint xs) : Result (M.rep p) := (M.series p).theorem_10_9.1

def next (p : Paint (x :: xs)) : Theta (M.obj p) (M.rep p.tail) x :=
  (M.step p _ (M.history p.tail)).val

theorem row (p : Paint (x :: xs)) : (M.next p).RowData (M.labels p) (M.labels p.tail) :=
  (M.step p _ (M.history p.tail)).property.1

theorem eligible (p : Paint (x :: xs)) (hd : 2 ≤ (M.obj p).sig.dim) : M.scope (M.next p) :=
  (M.step p _ (M.history p.tail)).property.2 hd

theorem recursion (p : Paint (x :: xs)) : M.rep p = (M.next p).rep := by
  unfold rep
  rw [build]
  rfl

/-- Every integral in the induction is defined and gives the full lift. -/
theorem integral (p : Paint (x :: xs)) (b : Witness (M.rep p.tail)) :
    Nonempty ((M.next p).Integral b) ∧ ∀ I : (M.next p).Integral b, (M.next p).Identifies I :=
  Series.full_integral (M.next p) (M.row p) (M.series p.tail) b

theorem output (p : Paint xs) (e : Fin 2) :
    Special (byBit (M.rep p) e) ∧ Unitary (byBit (M.rep p) e) := by
  obtain ⟨hn,hs,hu,hg,ha,_⟩ := (M.series p).theorem_5_1
  exact ⟨special ⟨hn,hs,hg,ha⟩ e,unitary hu e⟩

theorem cycle (p : Paint xs) (e : Fin 2) (he : e.val < twists xs p.kind)
    (d : CharacterLaw (M.obj p)) :
    (M.obj p).cycles.has (byBit (M.rep p) e).π (ACResult.linearPre e p.cycle) := by
  refine FinalTwist.cycle d (M.series p).theorem_10_9.2.1 e ?_
  intro hh
  rw [OrthogonalSign,(M.labels p).kind]
  rw [twists,hh] at he
  split at he
  · exact Or.imp_right And.left ‹_›
  · contradiction

end LiftPlan

end BMSZ.Theory
