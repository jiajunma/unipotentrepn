import CombUnipotent.Theory.SiegelSymTwistSeed

/-! # The genuine and ordinary Lee–Zhu parameters of the prescribed factors -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

variable (P : SiegelProblem)

variable (i : Characters P.s)

theorem genuine (hb : P.s = .B) :
    Index P.factors.chart (P.factors.ψ i) 1 ∨ Index P.factors.chart (P.factors.ψ i) 3 := by
  obtain ⟨e⟩ := basis P (.inl hb)
  have hi := odd P hb P.factors.k
  rcases SiegelCharacter.alternatives P.factors.chart.frame.native (.inl hb)
      (P.factors.natural i) (SiegelSeed.natural _ hb) with h|h
  · rw [h]
    exact (seed P hb).quartic e hi
  rw [h]
  exact ((seed P hb).other e).quartic e (by omega)

theorem ordinary (hd : P.s = .D) :
    Index P.factors.chart (P.factors.ψ i) (if P.factors.ψ i = 1 then 0 else 2) := by
  obtain ⟨e⟩ := basis P (.inr hd)
  obtain ⟨j,_,_,hj,_⟩ := SiegelCharacter.type_D P.factors hd
  have ht : P.factors.chart.frame.native.Natural 1 := hj ▸ P.factors.natural j
  split
  · rename_i h
    rw [h]
    exact Index.trivial
  rename_i hn
  have he := (SiegelCharacter.alternatives _ (.inr hd)
    (P.factors.natural i) ht).resolve_left hn
  rw [he]
  exact Index.trivial.other e

theorem parameters (h : P.s = .B ∨ P.s = .D) :
    ∃ α, SiegelBarrier.Parameter P i α ∧ ∃ T : Twist P.factors.chart (P.factors.ψ i),
      ∀ x, T.χ x ^ 4 = delta P.R x ^ α := by
  rcases h with hb|hd
  · rcases genuine P i hb with h|h
    · exact ⟨1,.inl ⟨hb,.inl rfl⟩,Index.realize (α := 1) h⟩
    exact ⟨3,.inl ⟨hb,.inr rfl⟩,Index.realize (α := 3) h⟩
  refine ⟨_,.inr ⟨hd,rfl⟩,Index.realize ?_⟩
  simpa using ordinary P i hd

end BMSZ.Theory.SiegelSymGeometry
