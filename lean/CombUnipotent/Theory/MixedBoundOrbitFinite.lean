import CombUnipotent.Theory.MixedBoundMatrixEstimates

/-! # Dominance on a finite union of matrix subsets -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    {U W : Set (End ℂ V)} (a : Fin k → Coordinate V)


theorem projection_empty : ¬ denseProjection (∅ : Set (End ℂ V)) a :=
  fun h ↦ one_ne_zero (h 1 (by simp))

theorem projection_union (h : denseProjection (U ∪ W) a) :
    denseProjection U a ∨ denseProjection W a := by
  by_contra! ht
  unfold denseProjection at ht
  push Not at ht
  obtain ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩ := ht
  apply mul_ne_zero hp' hq'
  apply h
  rintro x (hx|hx)
  · rw [map_mul,hp x hx,zero_mul]
  rw [map_mul,hq x hx,mul_zero]

theorem projection_finite {ι : Type} (s : Set ι) (hs : s.Finite)
    (f : ι → Set (End ℂ V)) (h : denseProjection (⋃ i ∈ s, f i) a) :
    ∃ i ∈ s, denseProjection (f i) a := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    simp only [Set.biUnion_empty] at h
    exact (projection_empty a h).elim
  | @insert i s hi _ ih =>
    rw [Set.biUnion_insert] at h
    rcases projection_union a h with h|h
    · exact ⟨i,Set.mem_insert _ _,h⟩
    obtain ⟨j,hj,hj'⟩ := ih h
    exact ⟨j,Set.mem_insert_of_mem _ hj,hj'⟩

end BMSZ.Theory.MixedBound
