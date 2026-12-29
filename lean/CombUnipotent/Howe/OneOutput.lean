import CombUnipotent.Howe.OneSmall

/-!
# Nonvanishing of a row with a small source

Evaluate the actual twisted coinvariant projection on the preceding
label. Only nonvanishing, rather than simplicity of the preceding row,
enters the construction of a nonzero pure tensor class.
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
open Analysis (pureTensor)
open Analysis.SectionTen
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

abbrev prior := (tower P).rep p.kind.dual p.tail.sign (row P p.tail)

theorem prior_nonzero :
    Nontrivial (prior P p).V ↔ Nontrivial (row_rep P p.tail).V := by
  rw [prior,← p.dual]
  rfl

theorem prior_genuine :
    Genuine (SourceGroup p).native.defining (operators (prior P p)) := by
  unfold prior SourceGroup
  rw [← p.dual]
  exact row_genuine P p.tail

theorem before_genuine :
    Genuine (SourceGroup p).native.defining (inputAction p (prior P p)) :=
  twist_genuine (pre p) (op_kernel _ _ _) (prior_genuine P p)

variable (hd : (SourceGroup p).sig.dim ≤ 1) (b : Nontrivial (row_rep P p.tail).V)
include hd b

theorem small_calculation (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    Nontrivial (LiftSpace Q.ω (inputAction p (prior P p))) := by
  have := (prior_nonzero P p).mpr b
  exact Q.small_nonzero ((tail_smooth P p).twist (pre p)) (before_genuine P p) hd
    (source_one_target p)

theorem small_row_nonzero : Nontrivial (row_rep P p).V := by
  have := (tail_smooth P p).poly
  exact (row_nonzero P p (P (row_pair p)) (tail_smooth P p) (tail_label P p)).mpr
    (small_calculation P p hd b _)

theorem small_pure (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    letI := (tail_smooth P p).poly
    ∃ x u, rowProjection P p Q (tail_smooth P p) (tail_label P p) (pureTensor x u) ≠ 0 := by
  have := (tail_smooth P p).poly
  exact (row_pure_test P p Q (tail_smooth P p) (tail_label P p)).mp (small_row_nonzero P p hd b)

end BMSZ.Howe.SmoothTower
