import CombUnipotent.Howe.IterateExistence

/-!
# When the integral iteration agrees with the full one

A nonzero quotient of a simple full row is the full row. At a compact
source the single integral projection is an isomorphism even for
a reducible or zero input.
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


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {xs : DualPart} {x : ℕ} {i : Index} (P : Choices)

theorem row_tag (p : Paint xs) : tag p.kind p.sign (label (row_rep P p)) = row P p :=
  (member P _ (row_member P p)).2

namespace Iterates

variable {p : Paint xs} (h : Iterates p i)
include h

theorem agrees_iff :
    row P p = i ↔ Nonempty (Action.Match (row_rep P p) (repAt p i)) := by
  constructor
  · rintro rfl
    exact ⟨matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)⟩
  rintro ⟨e⟩
  exact (row_tag P p).symm.trans ((congrArg _ (label_eq e)).trans h.tag_rep)

theorem agrees (s : (row_rep P p).Simple) (n : Nontrivial (repAt p i).V) : row P p = i :=
  (h.agrees_iff P).mpr (match_of_quotient s (h.quotient P) n)

theorem simple_full (n : Nontrivial (repAt p i).V) :
    (row_rep P p).Simple ↔ row P p = i := by
  refine ⟨fun s ↦ h.agrees P s n,?_⟩
  intro e
  obtain ⟨t⟩ := (h.agrees_iff P).mp e
  exact (simple_match t).mpr (h.simple_iff.mpr n)

omit h in
theorem first {q : Paint [x]} (a : Iterates q i) : row P q = i := by
  obtain ⟨j,hj,Q,_,_,D,rfl⟩ := (iterates_step q _).mp a
  have he : j = row P q.tail := (iterates_start _ _).mp hj
  subst j
  have u := tail_smooth P q
  have : PolynormableSpace ℂ (sourceAt q (seed q.tail)).V := u.poly
  have := (SourceGroup q).compact_iff_rank.mpr (small_rank (first_source q))
  have hi := D.injective_iff.mpr (SchrödingerPair.compact_kernel D.matrix D.paired)
  have f := rowIdentification P q D u (tail_label P q) hi
  exact (row_tag P q).symm.trans (congrArg _ (label_eq f))

end Iterates

theorem truncated_agreement (p : Paint xs) (u : xs.length ≤ 1) (h : Iterates p i) :
    row P p = i := by
  match xs with
  | [] => exact ((iterates_start p i).mp h).symm
  | [_] => exact h.first P
  | _ :: _ :: _ => simp at u

end BMSZ.Howe.SmoothTower
