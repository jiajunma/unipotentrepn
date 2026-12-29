import CombUnipotent.Howe.SmoothArrow

/-!
# Identification with the twisted full lift on any representative

The calculation can use any source isomorphic to the recursive label
and any normalized oscillator for the two standard groups. The
comparison includes the Fréchet topology.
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
variable (p : Paint (x :: xs)) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X : Action (SourceGroup p).G} [PolynormableSpace ℂ X.V]
  (a : CasselmanWallach (cover p.kind.dual p.tail.sign) (operators X))
  (e : row P p.tail = tag p.kind.dual p.tail.sign (label X))

abbrev inputAction (X : Action (SourceGroup p).G) :=
  (pre p).twist (operators X)

/-- The actual action on the Hausdorff quotient with the post-lift twist. -/
def calculation (X : Action (SourceGroup p).G) [PolynormableSpace ℂ X.V] :
    Action (TargetGroup p).G :=
  GoodTower.twist (post p).val (Q.fullObject (inputAction p X))

include a in
theorem calculation_cw :
    CasselmanWallach (cover p.kind p.sign) (operators (calculation p Q X)) :=
  twist_cw (post p) (Q.full_casselmanWallach (a.twist (pre p)))

include a e in
theorem step_formula :
    row P p = tag p.kind p.sign (label (calculation p Q X)) := by
  let Y := GoodTower.twist (pre p).val X
  have b : CasselmanWallach (cover p.kind.dual p.tail.sign) (operators Y) :=
    twist_cw (pre p) a
  have : PolynormableSpace ℂ Y.V := b.poly
  have c : CasselmanWallach (cover p.kind p.sign) (operators (Q.fullObject (inputAction p X))) :=
    Q.full_casselmanWallach (a.twist (pre p))
  rw [step,e,op_tagged P false (bit p.before) a]
  exact (congrArg (fun v ↦ (op P p.kind p.sign true (bit p.after)).perm v)
    (lift_tagged P (row_pair p) Q b)).trans (op_tagged P true (bit p.after) c)

def row_rep (p : Paint xs) := (tower P).rep p.kind p.sign (row P p)

def comparison (a : CasselmanWallach (cover p.kind.dual p.tail.sign) (operators X))
    (e : row P p.tail = tag p.kind.dual p.tail.sign (label X)) :
    Action.Match (calculation p Q X) (row_rep P p) := by
  rw [row_rep,step_formula P p Q a e]
  exact chosen P (calculation_cw p Q a)

include a e in
theorem step_iff {Y : Action (TargetGroup p).G} :
    row P p = tag p.kind p.sign (label Y) ↔ Nonempty (Action.Match (calculation p Q X) Y) := by
  rw [step_formula P p Q a e]
  exact (tag_injective _ _).eq_iff.trans (label_iff (calculation_cw p Q a))

theorem tail_smooth :
    CasselmanWallach (cover p.kind.dual p.tail.sign)
      (operators ((tower P).rep p.kind.dual p.tail.sign (row P p.tail))) :=
  (member P _ (tail_member P p)).1

theorem tail_label :
    row P p.tail = tag p.kind.dual p.tail.sign
      (label ((tower P).rep p.kind.dual p.tail.sign (row P p.tail))) :=
  (member P _ (tail_member P p)).2.symm

end BMSZ.Howe.SmoothTower
