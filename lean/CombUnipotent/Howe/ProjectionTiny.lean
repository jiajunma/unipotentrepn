import CombUnipotent.Howe.ProjectionOrigin
import CombUnipotent.Howe.ProjectionCompact
import CombUnipotent.Howe.Line

/-!
# All small target groups in the painted recursion

The odd line and the metaplectic kernel at dimension zero can
occur at the empty diagram. At a nonempty diagram the only
remaining small target has dimension zero and is linear.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult Module
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

theorem tiny_target (h : (TargetGroup p).sig.dim ≤ 1) :
    (TargetGroup p).sig.dim = 0 ∧ (TargetGroup p).sig.kind ≠ .M ∧
    (TargetGroup p).sig.kind ≠ .B := by
  have hx : 0 < x := (GoodParameter.parameter p).orbit.head_pos
  have kx : (0 : ℝ) < x := by exact_mod_cast hx
  have kz : (0 : ℝ) ≤ xs.sum := by positivity
  have kh : ((TargetGroup p).sig.dim : ℝ) ≤ 1 := by exact_mod_cast h
  have e := painted_dimension p
  change ((TargetGroup p).sig.dim : ℝ) = _ at e
  rw [List.sum_cons,Nat.cast_add,← target_kind] at e
  have hB : (TargetGroup p).sig.kind ≠ .B := by
    intro k
    rw [k,Kind.shift] at e
    linarith
  have b := ActualMargins.dim_parity (TargetGroup p).sig
  rw [ite_eq_right hB] at b
  have z : (TargetGroup p).sig.dim = 0 := by omega
  refine ⟨z,?_,hB⟩
  intro k
  rw [k,Kind.shift,z,Nat.cast_zero] at e
  linarith

variable (P : Choices)

theorem tiny_cycle (hd : (TargetGroup p).sig.dim ≤ 1) :
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨z,hm,hb⟩ := tiny_target p hd
  have : Subsingleton (TargetGroup p).G :=
    Stage.trivial (S := diagramStage p rfl) z ((atCover p).linear hm)
  have : CompactSpace (groupAt p.kind p.sign).G :=
    (TargetGroup p).compact_iff_rank.mpr (small_rank hd)
  let χ := UnitaryCharacter.trivial (TargetGroup p).G
  have q : InitialCharacter (S := TargetGroup p) χ :=
    ⟨fun h ↦ (hb h).elim,fun h ↦ (hm h).elim,fun _ _ _ ↦ rfl⟩
  obtain ⟨f,hf⟩ := GoodCoinvariant.Scalar.iso (line_simple χ) (compact_target_all P p).1
    (fun g ↦ by
      rw [Subsingleton.elim g 1]
      exact ⟨1,fun x ↦ by rw [map_one,one_smul]; rfl,fun x ↦ by rw [map_one,one_smul]; rfl⟩)
  let i : Action.Match (GLUnitary.line χ.val) (row_rep P p) := matchOfEquiv f hf
  exact match_reading (paintCycles p) i (origin_read p χ hd q)

theorem small_cycle {ys : DualPart} (q : Paint ys) (h : (groupAt q.kind q.sign).sig.dim ≤ 1) :
    (paintCycles q).has (operators (row_rep P q)) q.cycle := by
  cases ys with
  | nil => exact seed_cycle P q
  | cons y ys => exact tiny_cycle q P h

end BMSZ.Theory.Paper.Howe
