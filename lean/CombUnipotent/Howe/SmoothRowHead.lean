import CombUnipotent.Howe.SmoothProjection
import CombUnipotent.Howe.SmoothMaximal

/-!
# The positive quotient criterion at a twisted row

Assume only simplicity of the preceding row. Every nonzero
unitarizable quotient at the next row is simple. When the full
row is nonzero it has a unique maximal proper closed submodule.
The dimension and positivity hypotheses on the new row are separate.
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

open Analysis.SectionTen UnitaryLift
variable (p : Paint (x :: xs)) (b : (row_rep P p.tail).Simple)
include b

theorem input_irr :
    (tower P).Irr p.kind.dual p.tail.sign
      ((op P p.kind.dual p.tail.sign false (bit p.before)).perm (row P p.tail)) := by
  rw [← p.dual]
  exact (op P _ _ _ _).irr.mpr ⟨row_member P p.tail,b⟩

theorem row_kernel : InductionStep.Howe (operators (row_rep P p)) := by
  let x₀ := (op P p.kind.dual p.tail.sign false (bit p.before)).perm (row P p.tail)
  let F := output P p.kind p.sign p.tail.sign x₀
  have u := input_irr P p b
  have t := closed P (row_pair p) u.1
  have m := twisted_match ((op P p.kind p.sign true (bit p.after)).model _ t)
  erw [op_value] at m
  have k : InductionStep.Howe (operators (GoodTower.twist (post p).val F)) :=
    (lift_kernel P (row_pair p) u).twist (post p)
  rw [row_rep,step]
  exact howe_quotient k (quotient_after (Action.quotient_self _) m)

theorem row_head (hn : Nontrivial (row_rep P p).V) :
    ∃! M : Invariant (operators (row_rep P p)), MaximalIn (whole (operators (row_rep P p))) M := by
  have a : CasselmanWallach (cover p.kind p.sign) (operators (row_rep P p)) := row_smooth P p
  exact a.simple_head (row_kernel P p b)

theorem row_positive {Y : Action (TargetGroup p).G} (q : (row_rep P p).Quotient Y)
    (u : Unitarizable Y) (hn : Nontrivial Y.V) : Y.Simple :=
  positive_simple (d := cover p.kind p.sign) (row_smooth P p) (row_kernel P p b) q u hn

theorem simple_of_positive (u : Unitarizable (row_rep P p)) (hn : Nontrivial (row_rep P p).V) :
    (row_rep P p).Simple := row_positive P p b (Action.quotient_self _) u hn

end BMSZ.Howe.SmoothTower
