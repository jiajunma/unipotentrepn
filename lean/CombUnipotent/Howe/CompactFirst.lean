import CombUnipotent.Howe.CompactVacuumPure

/-!
# An invariant vector on the actual first row of a compact tie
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
variable {x : ℕ} (P : Choices)

theorem first_fixed (p : Paint [x]) [CompactSpace (TargetGroup p).G]
    (ho : p.kind = .B) (hq : (TargetGroup p).sig.q = 0) :
    ∃ y : (row_rep P p).V, y ≠ 0 ∧ ∀ g, (row_rep P p).act g y = y := by
  let Q := P (row_pair p)
  have hd : (SourceGroup p).sig.dim = 0 := by
    have h := source_dimension p
    rw [ho] at h
    simpa [Kind.dual,Kind.shift] using h
  have hk : ¬unitaryGrade (TargetGroup p).sig.kind := by
    rw [target_kind,ho]
    simp [unitaryGrade]
  obtain ⟨δ,_,e,j,hj,hr,he⟩ := one_model p Q P
  have ht : Vacuum.vector Q.dim ∈ Set.range j := by
    rw [hr,firstSpace,ite_eq_left hd]
    trivial
  obtain ⟨y,hy⟩ := ht
  refine ⟨y,fun hz ↦ vector_nonzero Q.dim (hy.symm.trans (by rw [hz,map_zero])),?_⟩
  intro g
  apply hj.injective
  rw [he,hy]
  erw [definite_post p hq g,one_smul]
  exact target_vacuum_fixed Q hk g

variable (p : Paint [x,x]) [CompactSpace (SourceGroup p).G]

theorem tie_fixed (hm : p.kind = .M) :
    ∃ y : (prior P p).V, y ≠ 0 ∧ ∀ g, inputAction p (prior P p) g y = y := by
  obtain ⟨e,hq⟩ := tie_compact p (.inr hm)
  have hc : CompactSpace (TargetGroup p.tail).G := by
    unfold TargetGroup
    rw [p.dual]
    exact inferInstanceAs (CompactSpace (SourceGroup p).G)
  have h : ∃ y : (prior P p).V, y ≠ 0 ∧ ∀ g, (prior P p).act g y = y := by
    unfold prior
    rw [← p.dual]
    exact first_fixed P p.tail (by rw [p.dual,hm];rfl) hq
  obtain ⟨y,hy,f⟩ := h
  refine ⟨y,hy,fun g ↦ ?_⟩
  change (pre p).val g • (prior P p).act g y = y
  erw [f g,e]
  exact one_smul ℂ y

end BMSZ.Howe.SmoothTower
