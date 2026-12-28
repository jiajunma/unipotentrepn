import CombUnipotent.Theory.SiegelSymActionCongruence

/-! # Unitary substitutions on the polynomial numerator -/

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

abbrev MatrixSpace (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def ViaCongruence : Prop :=
  ∀ k : R.native.K, ∃ M ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ x,
    D.coords (x*k) = Mᵀ * D.coords x * M

def orientMatrix (b : Bool) (M : MatrixSpace n) (i j) := star b (M i j)

theorem opposite_matrix (b : Bool) (M : MatrixSpace n) :
    opposite (orientMatrix b M) = orientMatrix b Mᴴ := by
  funext i j
  cases b <;> rfl

theorem pullback_matrix (b : Bool) (a : ℤ) (p : Polynomials n) (k : R.native.K)
    (M : MatrixSpace n) (hk : ∀ x, D.coords (x*k) = Mᵀ * D.coords x * M) :
    L.τ k.val (D.embed b a p) = (D.twist k * star b (D.δ k) ^ (-a)) •
      D.embed b a (Motion.apply (tensor (orientMatrix b M)) p) := by
  apply D.pullback b a p k (orientMatrix b M)
  intro x
  rintro ⟨i,j⟩
  have hz : D.Z (x*k) (i,j) = substitute (tensor M) (D.Z x) (i,j) :=
    (congrArg (fun T ↦ T i j) (hk x)).trans (D.coordinates x _ i j).symm
  cases b
  · exact hz
  exact (congrArg conj hz).trans (substitute_bar _ _ _)

theorem stable_matrix (h : D.Congruences) (b : Bool) (a : ℤ) (M : MatrixSpace n)
    (hu : M ∈ Matrix.unitaryGroup (Fin n) ℂ) {V : Submodule ℂ L.X}
    (hv : Stable L V) {p : Polynomials n} (hp : D.embed b a p ∈ V) :
    D.embed b a (Motion.apply (tensor (orientMatrix b M)) p) ∈ V := by
  obtain ⟨k,hk⟩ := h M hu
  have ht := hv k _ hp
  rw [D.pullback_matrix b a p k M hk] at ht
  exact (V.smul_mem_iff (D.factor_ne b a k)).mp ht

end Picture

end BMSZ.Theory.SiegelSymSpectrum
