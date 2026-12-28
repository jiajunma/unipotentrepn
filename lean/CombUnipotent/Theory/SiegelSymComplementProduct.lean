import CombUnipotent.Theory.SiegelSymComplementReverse

/-! # Complement all columns in a flag of minors -/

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

theorem complement_weight (x : Fin n → ℤ) (m : ℤ) (r : ℕ) :
    column n (n-r) + liftWeight (mirror x) m =
      liftWeight (mirror (column n r + x)) (m+1) := by
  funext i
  simp only [column,liftWeight,mirror,Pi.add_apply,Fin.val_rev]
  split <;> split <;> omega

theorem weight_unique {p : Polynomials n} {x y : Fin n → ℤ} (hx : Model p x) (hy : Model p y) :
    x = y := by
  funext i
  have h : 2 * (x i : ℂ) = 2 * (y i : ℂ) :=
    (smul_left_injective ℂ hx.ne) ((hx.degree i).symm.trans (hy.degree i))
  exact_mod_cast mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) h

variable (H : D.Data) (k : R.native.K) (hk : D.Reversal k)
include H hk

theorem product {r : ℕ} {p : Polynomials n} (hf : Fischer.Flag (minor n) r p) (hr : r ≤ n) :
    ∃ (x : Fin n → ℤ) (m : ℤ) (q : Polynomials n), Model p x ∧
      Model q (liftWeight (mirror x) m) ∧
      ∀ y, eval (D.point false (y*k)) q =
        (D.coords y).det ^ m * eval (D.point true y) p := by
  induction hf with
  | unit =>
    refine ⟨0,0,1,Model.unit,?_,fun y ↦ by simp⟩
    have he : liftWeight (mirror (0 : Fin n → ℤ)) 0 = 0 := by
      funext i; simp [liftWeight,mirror]
    rw [he]
    exact Model.unit
  | @mul j r p _ hj _ ih =>
    have h := hj.trans hr
    obtain ⟨x,m,q,hp,hq,he⟩ := ih h
    refine ⟨_,m+1,minor n (n-j) * q,hp.extend h,?_,?_⟩
    · rw [← complement_weight]
      exact hq.extend (Nat.sub_le n j)
    intro y
    rw [map_mul,map_mul,D.complementary H k hk j h y,he,zpow_add₀ (D.det_ne H _),zpow_one]
    ring

end Picture

end BMSZ.Theory.SiegelSymSpectrum
