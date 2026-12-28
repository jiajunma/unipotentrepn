import CombUnipotent.Theory.SiegelSymActionSimple

/-! # Symmetric unitary matrix data in a normalized section model -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

structure Data (D : Picture B n) : Prop where
  rotations : D.Congruences
  via : D.ViaCongruence
  unitary : ∀ k, D.coords k ∈ Matrix.unitaryGroup (Fin n) ℂ
  det : ∀ k, (D.coords k).det = (D.coords 1).det * D.δ k
  finite : ∀ b a p, FiniteDimensional ℂ (generated L (D.embed b a p))

def point (b : Bool) (k : R.native.K) (j : Slot (Fin n)) := star b (D.Z k j)

def orientation (b : Bool) (k : R.native.K) : MatrixSpace n :=
  Matrix.of fun i j ↦ D.point b k (i,j)

theorem orientation_false (k : R.native.K) : D.orientation false k = D.coords k := rfl

theorem orientation_true (k : R.native.K) : D.orientation true k = (D.coords k)ᴴ := by
  ext i j
  change conj (D.Z k (i,j)) = conj (D.Z k (j,i))
  rw [D.sym]

theorem at_entry (b : Bool) (k : R.native.K) (i j : Fin n) :
    eval (D.point b k) (entry i j) = D.orientation b k i j := by
  simp only [SiegelJacobi.entry,map_mul,eval_C,map_add,eval_X,point,D.sym k i j]
  change _ = star b (D.Z k (i,j))
  rw [D.sym k i j]
  ring

theorem at_minor (b : Bool) (k : R.native.K) (r : ℕ) (h : r ≤ n) :
    eval (D.point b k) (minor n r) =
      ((D.orientation b k).submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  rw [SiegelJacobi.minor_eq h,RingHom.map_det]
  congr 1
  ext i j
  exact D.at_entry b k _ _

theorem vanishes (b : Bool) (a : ℤ) (p : Polynomials n) :
    D.embed b a p = 0 ↔ ∀ x, eval (D.point b x) p = 0 := by
  constructor
  · intro h x
    have ht := D.evaluate b a p x
    rw [h,map_zero,zero_apply] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left (D.factor_ne b a x)
  intro h
  apply B.inj
  apply ContinuousMap.ext
  intro x
  rw [D.evaluate,map_zero,zero_apply]
  exact mul_eq_zero_of_right _ (h x)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
