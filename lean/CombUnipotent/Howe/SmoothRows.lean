import CombUnipotent.Howe.SmoothOperation
import CombUnipotent.Theory.RowCharacters

/-!
# The full smooth recursion of JAMS (3.16)

The source of a nonempty painting is its given descent. The first
character is applied at the source and the second after the full
lift. No choice of a simple quotient is part of this definition.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
variable (P : Choices) {xs : DualPart} {x : ℕ}

theorem row_pair (p : Paint (x :: xs)) : dual p.kind p.sign p.tail.sign := by
  refine ⟨valid_of_parameter (GoodParameter.parameter p).valid,?_⟩
  rw [← p.dual]
  exact valid_of_parameter (GoodParameter.parameter p.tail).valid

def row : {ys : DualPart} → Paint ys → Index
  | [], p => seed p
  | _ :: _, p =>
    (op P p.kind p.sign true (bit p.after)).perm
      ((tower P).lift p.kind p.sign p.tail.sign
        ((op P p.tail.kind p.tail.sign false (bit p.before)).perm (row p.tail)))

theorem start (p : Paint []) : row P p = seed p := rfl

theorem step (p : Paint (x :: xs)) :
    row P p = (op P p.kind p.sign true (bit p.after)).perm
      ((tower P).lift p.kind p.sign p.tail.sign
        ((op P p.kind.dual p.tail.sign false (bit p.before)).perm (row P p.tail))) := by
  rw [row,p.dual]

theorem row_member (p : Paint xs) : row P p ∈ (tower P).cw p.kind p.sign := by
  induction xs with
  | nil => exact (seed_simple P p).1
  | cons y ys ih =>
    have a := ih p.tail
    rw [p.dual] at a
    rw [step]
    exact ((op P _ _ _ _).cw _).mp (closed P (row_pair p) (((op P _ _ _ _).cw _).mp a))

theorem row_smooth (p : Paint xs) :
    CasselmanWallach (cover p.kind p.sign) (operators ((tower P).rep p.kind p.sign (row P p))) :=
  (member P _ (row_member P p)).1

theorem row_series (p : Paint xs) :
    UnitaryLift.Series ((tower P).rep p.kind p.sign) ((tower P).cw p.kind p.sign) (row P p) :=
  series P _ _ _ (row_member P p)

theorem tail_member (p : Paint (x :: xs)) :
    row P p.tail ∈ (tower P).cw p.kind.dual p.tail.sign := by
  rw [← p.dual]
  exact row_member P p.tail

theorem input_member (p : Paint (x :: xs)) :
    (op P p.kind.dual p.tail.sign false (bit p.before)).perm (row P p.tail) ∈
      (tower P).cw p.kind.dual p.tail.sign :=
  ((op P _ _ _ _).cw _).mp (tail_member P p)

theorem row_independent (P' : Choices) (p : Paint xs) : row P p = row P' p := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [step,step,op_independent P _ _ true _ P',lift_independent P (row_pair p)
      (input_member P p) P',op_independent P _ _ false _ P',ih p.tail]
    rfl

/-- Ordinary labels for the separation argument in §5. -/
def recursion : Recursion (tower P) where
  det s z e := (op P s z false e).perm
  negative s z e := (op P s z true e).perm
  trivial s z := op_zero P s z false
  det_irr h e := (op P _ _ false e).irr.mpr h
  negative_irr h e := (op P _ _ true e).back h
  rep p := row P (ordinaryPaint p)
  pairs p := row_pair (ordinaryPaint p)
  eq_3_16 p := by
    rw [row,before,after]
    rfl

end BMSZ.Howe.SmoothTower
