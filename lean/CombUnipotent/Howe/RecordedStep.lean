import CombUnipotent.Howe.GradedFull
import CombUnipotent.Howe.RecordedSigns
import CombUnipotent.Howe.AlgebraicHistory
import CombUnipotent.Howe.ProjectionUpper

/-!
# A regular step of the algebraic upper bound

Use the marked calculation on the signed input. Descent is computed
at the actual two dimensions. Apply the output sign to the surviving
marking and use monotonicity on subcycles of the painted source.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.RootDensity Analysis.Positive.ClassicalRoots
open Theory.GoodTower Construction RowCharacters Orbit Orbit.MYD _root_.ILS _root_.ACResult
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Fock OrbitFibre.Polarized BMSZ.AC

variable {xs : DualPart} {x : ℕ} {w : MarkedCycle}

theorem retype_recorded {s t : Kind} {z : Signs} (h : s = t)
    {A : AlgebraicRow (groupAt s z)}
    (a : A.M.Recorded (cover s z) xs w) :
    (retypeRow h A).M.Recorded (cover t z) xs w := by
  subst t
  exact a

variable (p : Paint (x :: xs)) {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {A : AlgebraicRow (SourceGroup p)} {B : AlgebraicRow (TargetGroup p)}

theorem recorded_step (h : 2 ≤ (TargetGroup p).sig.dim) (hs : AlgebraicStep p Q A B)
    (hr : A.M.Recorded Q.source (SquareRoot.orbit p.tail) w) (le : w ≤ p.tail.cycle) :
    ∃ v, B.M.Recorded Q.target (SquareRoot.orbit p) v ∧ v ≤ p.cycle := by
  obtain ⟨d,α,β,a,b,Z,M,hm,T,ht,U,hu,rfl⟩ := hs
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := (SourceGroup p).V) (W := (TargetGroup p).V) (ι := Fin d)
  let := moment_scalar (V := (SourceGroup p).V) (ι := Fin d)
  have hi := input_recorded p Q hr hm
  have hd := raw_dominance p h (free_nonneg hi.choose_spec.1)
    ((input_strict p.before).monotone le)
  obtain ⟨v,hv,hb⟩ := Z.recorded_upper Q (row_partition p h) (row_regular p h)
    (row_size p h) (w := inputMap p.before w) (by rw [row_descent p h]; exact hi) ht
  exact ⟨_,output_recorded p Q hv hu,
    ((output_strict p.after).monotone (hb.trans hd)).trans_eq (raw_formula p h)⟩

end BMSZ.Theory.Paper.Howe
