import CombUnipotent.Howe.RecordedStep
import CombUnipotent.Howe.LineProjection
import CombUnipotent.Howe.ZeroPolynomial
import CombUnipotent.Howe.HistorySmooth
import CombUnipotent.Howe.ProjectionTiny

/-!
# The algebraic origins

Separate the seed from a nonempty painting with a zero-dimensional
target. In the second case only a single deletion is possible. The
surjection to the actual nonzero compact row is an isomorphism by the
dimension bound on the polynomial model.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.RootDensity Analysis.Positive.ClassicalRoots
open Theory.GoodTower Construction RowCharacters Orbit Orbit.MYD _root_.ILS
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Fock OrbitFibre.Polarized BMSZ.AC Module

theorem recorded_seed {q : Paint []} {A : AlgebraicRow (groupAt q.kind q.sign)}
    (h : AlgebraicSeed q A) : A.M.Recorded (atCover q) (SquareRoot.orbit q) q.cycle := by
  obtain ⟨_,hj⟩ := h
  have hd : (groupAt q.kind q.sign).sig.dim ≤ 1 := by
    rw [empty_dimension]
    split <;> decide
  exact hj.recorded (line_cw (atCover q) (first q))
    (origin_read q (first q) hd (origin_correct _ _))

theorem retype_small {s t : Kind} {z : Signs} (e : s = t)
    {A : AlgebraicRow (groupAt s z)}
    (h : FiniteDimensional ℂ A.V ∧ finrank ℂ A.V ≤ 1) :
    FiniteDimensional ℂ (retypeRow e A).V ∧ finrank ℂ (retypeRow e A).V ≤ 1 := by
  subst t
  exact h

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

theorem tiny_tail (hz : (TargetGroup p).sig.dim = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hx : 0 < x := (GoodParameter.parameter p).orbit.head_pos
    have hy : 0 < y := (GoodParameter.parameter p.tail).orbit.head_pos
    have he := painted_dimension p
    change ((TargetGroup p).sig.dim : ℝ) = _ at he
    rw [hz,Nat.cast_zero,List.sum_cons,List.sum_cons,Nat.cast_add,Nat.cast_add] at he
    have b : -1 ≤ p.kind.shift := by cases p.kind <;> norm_num [Kind.shift]
    have a : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have c : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have d : (0 : ℝ) ≤ ys.sum := by positivity
    linarith

variable {B : AlgebraicRow (TargetGroup p)}

theorem tiny_dimension (hz : (TargetGroup p).sig.dim = 0) (h : AlgebraicHistory p B) :
    FiniteDimensional ℂ B.V ∧ finrank ℂ B.V ≤ 1 := by
  obtain rfl := tiny_tail p hz
  obtain ⟨A,ha,Q,d,α,β,a,b,Z,M,_,T,_,U,_,rfl⟩ := h
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  obtain ⟨j,hj⟩ := ha
  have := FiniteDimensional.of_injective j hj.injective
  have hx : finrank ℂ A.V ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective (f := j) hj.injective).trans_eq (finrank_self ℂ)
  exact Z.zero_quotient M hz (retype_small p.dual (A := A) ⟨inferInstance,hx⟩)

theorem recorded_tiny (hd : (TargetGroup p).sig.dim ≤ 1) (h : AlgebraicHistory p B) :
    B.M.Recorded (atCover p) (SquareRoot.orbit p) p.cycle := by
  obtain ⟨z,hm,_⟩ := tiny_target p hd
  have : Subsingleton (TargetGroup p).G :=
    Stage.trivial (S := diagramStage p rfl) z ((atCover p).linear hm)
  have : CompactSpace (groupAt p.kind p.sign).G :=
    (TargetGroup p).compact_iff_rank.mpr (small_rank hd)
  let P : Choices := BMSZ.Howe.SmoothTower.standard
  have := (compact_target_all P p).1.1
  obtain ⟨hf,hr⟩ := tiny_dimension p z h
  obtain ⟨_,j,hj⟩ := h.projects P
  exact (hj.line hr).recorded (row_smooth P p) (tiny_cycle p P hd)

end BMSZ.Theory.Paper.Howe
