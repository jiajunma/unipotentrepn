import CombUnipotent.Howe.ProjectionCharacter
import CombUnipotent.Howe.CompactTowerAll
import CombUnipotent.Howe.PolarTower

/-!
# Applying the projection to actual integral tests

In the compact cases both the full and integral recursion are
unconditional. For a matching sequence of vacuum characters the
nonvanishing test holds, independently of the kernel comparison.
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

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem passes_projection (h : Passes p) :
    (afterIntegral p D).Simple ∧ (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ z, l.f (fullClass P p Q z) = D.matrix.form.ker.mkQ z := by
  have ht : Passes p.tail := by rw [Passes] at h; exact h.1
  have e := integral_comparison p D ((passes_full P p.tail ht).2.symm.trans (tail_label P p))
  obtain ⟨s,r⟩ := passes_full P p h
  obtain ⟨f⟩ := ((integral_iterates p).agrees_iff P).mp r
  have b := (simple_match e).mpr ((simple_match f).mp s)
  have := (tail_smooth P p).poly
  have j := (row_simple_iff P p D (tail_smooth P p) (tail_label P p) b).mp s
  exact ⟨b,LinearMap.ker_eq_bot.mpr ((project_injective P p D).mpr j),D.injective_iff.mp j,
    rowIdentification P p D (tail_smooth P p) (tail_label P p) j,rfl,project_class P p D⟩

theorem compact_projection
    (k : CompactSpace (SourceGroup p).G ∨ CompactSpace (TargetGroup p).G) :
    (afterIntegral p D).Simple ∧ (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ z, l.f (fullClass P p Q z) = D.matrix.form.ker.mkQ z := by
  apply passes_projection
  rcases k with h|h
  · exact passes_compact_all p
  · exact passes_compact_target p

theorem aligned_head (h : Aligned P p) (t : Passes p.tail) :
    (afterIntegral p D).Simple ∧
    (∀ N : Invariant (operators (row_rep P p)),
      MaximalIn (whole (operators (row_rep P p))) N ↔ N.val = (project P p D).ker) ∧
    (Unitarizable (row_rep P p) ↔ Function.Injective (project P p D)) := by
  have e := integral_comparison p D ((passes_full P p.tail t).2.symm.trans (tail_label P p))
  have n := (nontrivial_match e).mpr (aligned_integral_nonzero P p h)
  obtain ⟨s,u,_,a⟩ := passes_analytic P p.tail t
  have b := step_unitary p D ((prior_order P p).mpr a) ((prior_unitary P p).mpr u)
  have := (tail_smooth P p).poly
  exact ⟨(project_head P p D s b n).1,(project_head P p D s b n).2,
    (row_unitary_iff P p D (tail_smooth P p) (tail_label P p) s b n).trans
      (project_injective P p D).symm⟩

end BMSZ.Theory.Paper.Howe
