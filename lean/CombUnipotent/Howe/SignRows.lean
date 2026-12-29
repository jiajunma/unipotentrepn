import CombUnipotent.Howe.SignCoordinates
import CombUnipotent.Howe.SmoothArrow

/-!
# Change of the two real signs at a row

The input determinant and output negative-block determinant are those
of the very painting used to compute the next smooth quotient.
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
variable {xs : DualPart} {x : ℕ}

theorem op_square {S : ClassicalGroup} (d : S.CoverData) (b : Bool) (i : Fin 2) (g : S.G) :
    (opChar d b i).val g * (opChar d b i).val g = 1 := by
  fin_cases i
  · exact one_mul (1 : ℂ)
  · exact sign_square d b g

variable (p : Paint (x :: xs))

theorem pre_square (g : (SourceGroup p).G) : (pre p).val g * (pre p).val g = 1 :=
  op_square _ false (bit p.before) g

theorem post_square (g : (TargetGroup p).G) : (post p).val g * (post p).val g = 1 :=
  op_square _ true (bit p.after) g

open BMSZ.AC Analysis.SectionTen.Moment PolynomialImage
open Cycle.Stabilizer.SquareRoot

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X : Type} [AddCommGroup X] [Module ℂ X]

theorem input_sign {m : ℤ} (M : HC (Cycle.Stabilizer.SquareRoot.cover (SourceGroup p).space (SourceGroup p).sig.kind m) X)
    (hs : ClassicalCover (Cycle.Stabilizer.SquareRoot.cover (SourceGroup p).space (SourceGroup p).sig.kind m))
    (c : RealMatrix (Cycle.Stabilizer.SquareRoot.cover (SourceGroup p).space (SourceGroup p).sig.kind m)
      (ClassicalLift.compactLift Q.source.standard.line)) :
    ∃! N : HC (ClassicalLift.source (TargetGroup p) (SourceGroup p)) X,
      HC.Signed Q.source (pre p) M N :=
  HC.transport_sign Q.source (pre p) M hs (actual_sheets Q.dual Q.model.howe).1
    c (ClassicalLift.real_lifts Q).1 (pre_square p)

theorem output_sign (M : HC (ClassicalLift.target (TargetGroup p) (SourceGroup p)) X) :
    ∃! N : HC (ClassicalLift.target (TargetGroup p) (SourceGroup p)) X,
      HC.Signed Q.target (post p) M N :=
  HC.transport_sign Q.target (post p) M (actual_sheets Q.dual Q.model.howe).2
    (actual_sheets Q.dual Q.model.howe).2 (ClassicalLift.real_lifts Q).2
    (ClassicalLift.real_lifts Q).2 (post_square p)

end BMSZ.Howe.SmoothTower
