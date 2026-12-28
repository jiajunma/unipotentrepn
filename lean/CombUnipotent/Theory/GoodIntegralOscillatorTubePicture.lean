import CombUnipotent.Theory.GoodIntegralOscillatorCompactArrow
import CombUnipotent.Theory.GoodIntegralOscillatorQuatLines

/-! # Polynomial sections of the quaternionic orthogonal series -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

abbrev Polynomials (n : ℕ) := Poly (Slot (Fin n))

def star (b : Bool) (z : ℂ) := if b then conj z else z

def sign (b : Bool) (x : Fin n → ℤ) := if b then mirror x else x

/-- Sections evaluated on compact points. The coordinates are half of the skew
matrix, so their skew differences recover its entries. -/
structure Picture (B : ScalarSection u ψ L) (n : ℕ) where
  Z : R.native.K → Slot (Fin n) → ℂ
  skew : ∀ k i j, Z k (i,j) = -Z k (j,i)
  embed : Bool → ℤ → Polynomials n →ₗ[ℂ] L.X
  evaluate : ∀ b a p k, B.compact (embed b a p) k =
    star b (Quat.det R k) ^ (-a - (n:ℤ)) *
      MvPolynomial.eval (fun j ↦ star b (Z k j) / 2) p

namespace Picture

variable (D : Picture B n)

/-- The compact classification, expressed in highest vectors only. -/
structure Types (D : Picture B n) where
  label : (Fin n → ℤ) → Submodule ℂ L.X
  simple : ∀ x, Antitone x → Simple L (label x)
  classify : ∀ V, Simple L V → ∃ x, Antitone x ∧ label x = V
  vector : ∀ b x, Antitone x → ∀ a p, Model p (liftWeight x a) →
    D.embed b a p ∈ label (sign b x) ∧ D.embed b a p ≠ 0

def Rows : Prop :=
  ∀ b a V, Stable L V → Proj.Stable (V.comap (D.embed b a))

def Boosts : Prop :=
  ∀ b a (i : Fin n) p, Alternating p →
    D.embed b a (direction a i p) ∈ SiegelBarrier.first L (ℂ ∙ D.embed b a p)

theorem mode (t : ℤ) : Circle.mode B (t - n) (D.embed false (-t) 1) := by
  intro k
  rw [D.evaluate,neg_neg,map_one,mul_one]
  rfl

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
