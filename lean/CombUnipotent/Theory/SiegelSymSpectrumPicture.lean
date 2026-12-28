import CombUnipotent.Theory.SiegelSymCasimirMirror
import CombUnipotent.Theory.GoodIntegralOscillatorTubeEnter
import CombUnipotent.Theory.SiegelBarrierInput

/-! # A twisted compact picture with two polynomial charts -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

abbrev Polynomials (n : ℕ) := Poly (Slot (Fin n))

def sign (b : Bool) (x : Fin n → ℤ) := if b then mirror x else x

def offset (n d : ℕ) (b : Bool) : ℤ := if b then (n:ℤ)+1-d else d

/-- The common compact character is unchanged when one passes
to conjugate polynomial coordinates. -/
structure Picture (B : ScalarSection u ψ L) (n : ℕ) where
  Z : R.native.K → Slot (Fin n) → ℂ
  sym : ∀ k i j, Z k (i,j) = Z k (j,i)
  twist : R.native.K →* ℂ
  δ : R.native.K →* ℂ
  embed : Bool → ℤ → Polynomials n →ₗ[ℂ] L.X
  evaluate : ∀ b a p k, B.compact (embed b a p) k =
    twist k * star b (δ k) ^ (-a) * MvPolynomial.eval (fun j ↦ star b (Z k j)) p

namespace Picture
variable (D : Picture B n)

structure Types (D : Picture B n) where
  label : (Fin n → ℤ) → Submodule ℂ L.X
  simple : ∀ x, Antitone x → Simple L (label x)
  classify : ∀ V, Simple L V → ∃ x, Antitone x ∧ label x = V
  vector : ∀ b x, Antitone x → ∀ a p, Model p (liftWeight x a) →
    D.embed b a p ∈ label (sign b x) ∧ D.embed b a p ≠ 0

def Rows : Prop :=
  ∀ b a V, Stable L V → Proj.Stable (V.comap (D.embed b a))

def Boosts (d : ℕ) : Prop :=
  ∀ b a (i : Fin n) p, SiegelSymmetric.Symmetric p →
    D.embed b a (direction (offset n d b) a i p) ∈
      SiegelBarrier.first L (ℂ ∙ D.embed b a p)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
