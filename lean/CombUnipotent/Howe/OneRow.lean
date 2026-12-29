import CombUnipotent.Howe.OneOutput

/-!
# The smooth assertions of Theorem 10.9 at height zero and one

Nonvanishing and positivity give simplicity on the full quotient.
The coefficient estimate uses the same normalized dimensions as (6.4).
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


variable (P : Choices) {xs : DualPart} {x : ℕ}

theorem initial_order (p : Paint []) (μ : ℝ) :
    HasOrder (cover p.kind p.sign) (row_rep P p) μ := by
  have hd : (groupAt p.kind p.sign).sig.dim ≤ 1 := by
    rw [empty_dimension]
    split <;> decide
  have := (groupAt p.kind p.sign).compact_iff_rank.mpr (small_rank hd)
  exact compact_input_order (row_smooth P p) μ

theorem initial_row (p : Paint []) :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    ∀ μ : ℝ, HasOrder (cover p.kind p.sign) (row_rep P p) μ :=
  ⟨(seed_simple P p).2,seed_unitary P p,seed_genuine P p,initial_order P p⟩

theorem small_row (p : Paint (x :: xs)) (hd : (SourceGroup p).sig.dim ≤ 1)
    (b : (row_rep P p.tail).Simple) :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (rowOrder p) := by
  have := (SourceGroup p).compact_iff_rank.mpr (small_rank hd)
  exact ⟨row_compact_simple P p b (small_row_nonzero P p hd b.1),
    row_compact_unitary P p,row_genuine P p,row_compact_bound P p⟩

variable (p : Paint [x])

theorem one_row_nonzero : Nontrivial (row_rep P p).V :=
  small_row_nonzero P p (first_source p) (initial_row P p.tail).1.1

theorem one_row :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (rowOrder p) :=
  small_row P p (first_source p) (initial_row P p.tail).1

end BMSZ.Howe.SmoothTower
