import CombUnipotent.Howe.CompactTower

/-!
# Compact predecessors in the recursion of (3.16)

Put the coefficient estimate in the notation of JAMS p. 73. The
preceding row need only be simple for the simplicity implication.
The invariant metric and the bound hold for every compact predecessor.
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

variable (P : Choices) {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))

theorem source_dimension :
    ((SourceGroup p).sig.dim : ℝ) = xs.sum + p.kind.dual.shift := by
  rw [SourceGroup,← p.dual]
  exact painted_dimension p.tail

theorem source_kind : (SourceGroup p).sig.kind = p.kind.dual := by
  rw [SourceGroup,group_signature (row_pair p).2]

theorem target_kind : (TargetGroup p).sig.kind = p.kind := by
  rw [TargetGroup,painted_signature]

def rowOrder : ℝ :=
  ((SourceGroup p).sig.dim : ℝ) - (TargetGroup p).sig.kind.nu (TargetGroup p).sig.dim

theorem order_formula :
    rowOrder p = xs.sum + p.kind.dual.shift - p.kind.nu ((x :: xs).sum + p.kind.shift) := by
  rw [rowOrder,source_dimension,target_kind,TargetGroup,painted_dimension]

variable [CompactSpace (SourceGroup p).G]

theorem row_compact_unitary : Unitarizable (row_rep P p) := by
  have a := tail_smooth P p
  have := a.poly
  let m := comparison P p (P (row_pair p)) a (tail_label P p)
  exact (unitary_match m).mp (compact_twisted_unitary (P (row_pair p)) a (pre p) (post p))

theorem row_compact_bound :
    HasOrder (cover p.kind p.sign) (row_rep P p) (rowOrder p) := by
  have a := tail_smooth P p
  have := a.poly
  let m := comparison P p (P (row_pair p)) a (tail_label P p)
  exact (order_match m).mp (compact_twisted_order (P (row_pair p)) a (pre p) (post p))

theorem row_compact_simple (b : (row_rep P p.tail).Simple)
    (hn : Nontrivial (row_rep P p).V) : (row_rep P p).Simple :=
  simple_of_positive P p b (row_compact_unitary P p) hn

theorem row_compact_iff (b : (row_rep P p.tail).Simple) :
    (row_rep P p).Simple ↔ Nontrivial (row_rep P p).V :=
  ⟨fun h ↦ h.1,row_compact_simple P p b⟩

end BMSZ.Howe.SmoothTower
