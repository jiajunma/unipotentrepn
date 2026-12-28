import CombUnipotent.Theory.SiegelSymComplementSplit
import CombUnipotent.Theory.GoodIntegralOscillatorMotionPermutation

/-! # A compact representative reversing the symmetric coordinates -/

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
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)
open Skew.Compact (column)
open Matrix (fromBlocks)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

def Reversal (k : R.native.K) :=
  ∀ x, D.coords (x*k) = (D.coords x).submatrix Fin.rev Fin.rev

variable (H : D.Data)
include H

theorem reversal : ∃ k, D.Reversal k := by
  let σ : Equiv.Perm (Fin n) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  obtain ⟨k,hk⟩ := H.rotations _ (Motion.perm_unitary σ)
  refine ⟨k,fun x ↦ ?_⟩
  rw [hk]
  ext i j
  simp [Motion.perm,Matrix.mul_apply,mul_ite,ite_mul,σ]

theorem complementary (k : R.native.K) (hk : D.Reversal k)
    (r : ℕ) (hr : r ≤ n) (x : R.native.K) :
    eval (D.point false (x*k)) (minor n (n-r)) =
      (D.coords x).det * eval (D.point true x) (minor n r) := by
  rw [D.at_minor false _ _ (Nat.sub_le n r),D.at_minor true _ _ hr,
    orientation_true,orientation_false,hk]
  exact (complement hr (show D.coords x * (D.coords x)ᴴ = 1 from
    Matrix.mem_unitaryGroup_iff.mp (H.unitary x))).symm

end Picture

end BMSZ.Theory.SiegelSymSpectrum
