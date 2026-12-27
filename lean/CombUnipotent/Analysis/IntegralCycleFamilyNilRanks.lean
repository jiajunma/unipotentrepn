import CombUnipotent.Analysis.IntegralCycleFamilyNilMatrix
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicGraded
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionNoetherian

/-! # The regular nilpotent bound on an admissible source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace NilSupport

/-- Every nilpotent has ranks bounded by those of a single Jordan
block. This also applies to the zero vector space. -/
theorem below {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {x : Module.End ℂ V} (h : x ^ finrank ℂ V = 0) :
    Below x (List.replicate (finrank ℂ V) 1) := by
  intro n
  simp only [List.drop_replicate,List.sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id]
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := rank_step x n
    by_cases hc : column x n = 0
    · have he (k : ℕ) : powerRank x n = powerRank x (n+k) := by
        induction k with
        | zero => rfl
        | succ k hk =>
          have hz : column x (n+k) = 0 :=
            Nat.eq_zero_of_le_zero ((column_antitone x (Nat.le_add_right n k)).trans_eq hc)
          rw [hk,rank_step x (n+k),hz,zero_add,Nat.add_assoc]
      have hz := he (finrank ℂ V)
      have hh := pow_eq_zero_of_le (by omega : finrank ℂ V ≤ n + finrank ℂ V) h
      rw [powerRank,powerRank,hh,LinearMap.range_zero,finrank_bot] at hz
      unfold powerRank at hs ⊢
      omega
    omega

variable {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} (d : A.CoverData) {F : Layers A.V X}
  (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
  {H : Type} [Group H] {s : PolarOrbit.Cover H A.space} {ρ : A.native.K → H}

/-- A column of arbitrary length can be prepended to the regular
nilpotent partition of the source. Its pullback ideal acts nilpotently. -/
theorem annihilates (ha : Layers.Admits A.dk A.native.K.subtype π)
    (hm : QuotientDual.Admissible A.dk A.native.K.subtype π)
    (hext : Cycle.Extends s ρ f.compact) (b : ℕ) :
    ∃ m, power F.Gr (Polarized.input A.space (b :: List.replicate A.sig.dim 1)) m = ⊥ := by
  have := Polarized.graded_noetherian f
  have hs : Polarized.input A.space (b :: List.replicate A.sig.dim 1) =
      Polarized.output A.space (List.replicate (finrank ℂ A.V) 1) := by
    simp [Polarized.input,Polarized.output,DualPart.momentDescent,A.rank]
  rw [hs]
  apply Weak.nilpotent_of_support
  exact Weak.rank_support (d := d) f (fun _ hx ↦
    below (matrix f (A.native.paths_linear d.finite) ha hm hext hx))

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
