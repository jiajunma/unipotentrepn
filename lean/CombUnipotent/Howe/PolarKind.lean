import CombUnipotent.Howe.PolarAdjacent
import CombUnipotent.Howe.CompactPredecessor

/-!
# Reading the compact character test from the kind and the signatures

Vanishing exponent on an orthogonal or quaternionic symplectic middle
group needs no condition on the neighbouring signatures. The other
middle groups admit a comparison of the signed dimensions.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

open Symplectic.Two

variable (P : Choices) {x y : ℕ} {xs : DualPart} (p : Paint (x :: y :: xs))

theorem signs_automatic (b : p.kind ≠ .M) (d : p.kind ≠ .C) : AdjacentSigns p := by
  have hn : ¬(p.tail.kind = .B ∨ p.tail.kind = .D) := by
    rw [p.dual]
    cases h : p.kind <;> simp_all [Kind.dual]
  apply signs_off
  · by_contra! h
    exact hn (before_orth p (Bool.eq_true_of_not_eq_false h))
  by_contra! h
  exact hn (after_orth p.tail (Bool.eq_true_of_not_eq_false h))

theorem exponents_automatic (hk : p.kind = .C ∨ p.kind = .M ∨ p.kind = .Dstar) :
    EqualExponents p := by
  have h : ¬unitaryGrade (SourceGroup p).sig.kind := by
    rw [source_kind]
    rcases hk with a|a|a <;> simp [a,Kind.dual,unitaryGrade]
  rw [EqualExponents,Sharp.Matches,exponent_zero h,exponent_zero h]

theorem exponents_signed (h : imbalance (SourceGroup p.tail).sig =
    imbalance (TargetGroup p).sig) : EqualExponents p := by
  rw [EqualExponents,Sharp.Matches,h]

theorem aligned_symplectic (hk : p.kind = .C ∨ p.kind = .M) :
    Aligned P p ↔ Aligned P p.tail ∧ AdjacentSigns p :=
  aligned_adjacent P p (exponents_automatic p (hk.imp_right Or.inl))

theorem aligned_orthogonal (hk : p.kind = .D ∨ p.kind = .B ∨ p.kind = .Cstar)
    (h : imbalance (SourceGroup p.tail).sig = imbalance (TargetGroup p).sig) :
    Aligned P p ↔ Aligned P p.tail := by
  have a := signs_automatic p (by rcases hk with u|u|u <;> simp [u])
    (by rcases hk with u|u|u <;> simp [u])
  rw [aligned_adjacent P p (exponents_signed p h),and_iff_left a]

theorem aligned_dstar (hk : p.kind = .Dstar) : Aligned P p ↔ Aligned P p.tail := by
  have a := signs_automatic p (by simp [hk]) (by simp [hk])
  rw [aligned_adjacent P p (exponents_automatic p (.inr (.inr hk))),and_iff_left a]

end BMSZ.Howe.SmoothTower
