import CombUnipotent.Theory.SiegelSymActionRows

/-! # From the unitary congruence action to every row operation -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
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
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

def coords (x : R.native.K) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ D.Z x (i,j)

def Congruences : Prop :=
  ∀ M ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ k : R.native.K, ∀ x,
    D.coords (x*k) = Mᵀ * D.coords x * M

theorem coordinates (x : R.native.K) (M : Fin n → Fin n → ℂ)
    (i j : Fin n) : substitute (tensor M) (D.Z x) (i,j) =
      ((Matrix.of M)ᵀ * D.coords x * Matrix.of M) i j := by
  rw [substitute,Fintype.sum_prod_type]
  simp only [tensor,Matrix.mul_apply,Finset.sum_mul,
    Matrix.transpose_apply,Matrix.of_apply,coords]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem rotations (h : D.Congruences) : D.Rotations false := by
  intro H hh
  obtain ⟨A,h₀,hd,hu⟩ := exponential hh
  refine ⟨A,h₀,hd,fun t ↦ ?_⟩
  obtain ⟨k,hk⟩ := h _ (hu t)
  refine ⟨k,fun x ⟨i,j⟩ ↦ ?_⟩
  exact (congrArg (fun M ↦ M i j) (hk x)).trans (D.coordinates x _ i j).symm

theorem congruence_rows (h : D.Congruences) : D.Rows :=
  D.stable_rows (D.rotations h)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
