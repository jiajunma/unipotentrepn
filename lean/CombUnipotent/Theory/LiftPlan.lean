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

/-- Local data of the construction. At a nonempty row they concern a
source already constructed by the preceding sequence of rows. No nonvanishing,
cycle formula or irreducibility for the output is required here.
The selected nonempty row is part of the data so that its oscillator
is the one used in the subsequent comparison of smooth actions. -/
structure LiftPlan extends Stages where
  seed : ∀ p : Paint [], ∃ X : Smooth (obj p), Nonempty (Origin (obj p)) ∧
    ∃ L : Line X, L.Correct
  step : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
    (X : Smooth (obj p.tail)), Series p.tail X →
    {T : Theta (obj p) X x // T.RowData (labels p) (labels p.tail)}

namespace LiftPlan

variable (M : LiftPlan) {xs : DualPart} {x : ℕ}

/-- The seed and each full quotient are chosen only from local data. -/
def build : {ys : DualPart} → (p : Paint ys) → {X : Smooth (M.obj p) // Series p X}
  | [], p =>
    let X := (M.seed p).choose
    let h := (M.seed p).choose_spec
    ⟨X,.empty (M.labels p) h.1.some h.2.choose h.2.choose_spec⟩
  | _ :: _, p =>
    let a := build p.tail
    let t := M.step p a.val a.property
    ⟨t.val.rep,.next (M.labels p) (M.labels p.tail) t.val t.property a.property⟩

def rep (p : Paint xs) : Smooth (M.obj p) := (M.build p).val

theorem series (p : Paint xs) : Series p (M.rep p) := (M.build p).property

theorem result (p : Paint xs) : Result (M.rep p) := (M.series p).theorem_10_9.1

def next (p : Paint (x :: xs)) : Theta (M.obj p) (M.rep p.tail) x :=
  (M.step p _ (M.series p.tail)).val

theorem row (p : Paint (x :: xs)) : (M.next p).RowData (M.labels p) (M.labels p.tail) :=
  (M.step p _ (M.series p.tail)).property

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
