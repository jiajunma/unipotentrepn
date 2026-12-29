import CombUnipotent.Howe.CompactSizes

/-!
# Fixed vectors from a positive definite painted predecessor

The source of the lower lift has zero-dimensional defining
space. Its diagonal action is trivial even on a nontrivial
cover. The target vacuum and the post-lift negative sign are
both fixed on a positive definite orthogonal target.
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
open Symplectic.Two
variable {x : ℕ} {xs : DualPart} (P : Choices)

theorem definite_fixed (p : Paint (x :: xs)) [CompactSpace (TargetGroup p).G]
    (ho : p.kind = .B ∨ p.kind = .D) (hq : (TargetGroup p).sig.q = 0) :
    ∃ y : (row_rep P p).V, y ≠ 0 ∧ ∀ g, (row_rep P p).act g y = y := by
  let Q := P (row_pair p)
  have hd := compact_target_size p
  have hc := (SourceGroup p).compact_iff_rank.mpr (small_rank (by omega))
  have t := compact_tail_passes p
  have := (prior_nonzero P p).mpr (passes_full P p.tail t).1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : (prior P p).V)
  have a := tail_smooth P p
  have := a.poly
  have h : ¬unitaryGrade (TargetGroup p).sig.kind := by
    rw [target_kind]
    rcases ho with e|e <;> rw [e] <;> simp [unitaryGrade]
  let z := pureTensor x (Vacuum.vector Q.dim)
  refine ⟨rowProjection P p Q a (tail_label P p) z,?_,?_⟩
  · let f := comparison P p Q a (tail_label P p)
    intro hz
    apply Q.compact_fixed_pure (a.twist (pre p)) hx (vector_nonzero _)
      (fun g ↦ Q.zero_diagonal hd (before_genuine P p) g _)
    apply f.top.injective
    exact hz.trans (map_zero f.f).symm
  intro g
  erw [row_equivariant P p Q a (tail_label P p) g z,definite_post p hq g,one_smul]
  unfold z
  erw [Positive.Target.onTensor_pure,target_vacuum_fixed Q h g]

variable (p : Paint (x :: x :: xs)) [CompactSpace (SourceGroup p).G]

theorem compact_tie_fixed (hm : p.kind = .C ∨ p.kind = .M) :
    ∃ y : (prior P p).V, y ≠ 0 ∧ ∀ g, inputAction p (prior P p) g y = y := by
  obtain ⟨e,hq⟩ := tie_compact p hm
  have hc := (compact_source_iff p).mp inferInstance
  have ho : p.tail.kind = .B ∨ p.tail.kind = .D := by
    rw [p.dual]
    rcases hm with hm|hm <;> rw [hm] <;> simp [Kind.dual]
  have h : ∃ y : (prior P p).V, y ≠ 0 ∧ ∀ g, (prior P p).act g y = y := by
    unfold prior
    rw [← p.dual]
    exact definite_fixed P p.tail ho hq
  obtain ⟨y,hy,f⟩ := h
  refine ⟨y,hy,fun g ↦ ?_⟩
  change (pre p).val g • (prior P p).act g y = y
  erw [f g,e]
  exact one_smul ℂ y

end BMSZ.Howe.SmoothTower
