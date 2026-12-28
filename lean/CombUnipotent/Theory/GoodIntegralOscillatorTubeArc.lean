import CombUnipotent.Theory.GoodIntegralOscillatorVariationDerivative

/-! # Skew graph motion in the compact picture of the induced series -/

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
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

def reflected (b : Bool) (Z : Slot (Fin n) → ℂ) (j : Slot (Fin n)) := star b (Z j)

def negative (i : Fin n) (j : Slot (Fin n)) :=
  basic (i,true) (i,false) j.1 j.2 - basic (i,false) (i,true) j.1 j.2

def graph (i : Fin n) (Z : Slot (Fin n) → ℂ) (c : ℂ) (j : Slot (Fin n)) :=
  c * Variation.cross (i,false) (i,true) Z j + conj c * negative i j

/-- One off-diagonal real direction, in compact graph coordinates. -/
structure Arc (D : Picture B n) (i : Fin n) (c : ℂ) where
  path : ℝ → R.G
  direction : Direction path
  moves : ∀ x, ∃ (d : ℝ → ℂ) (y : ℝ → R.native.K),
    d 0 = 1 ∧ HasDerivAt d (-2 * (c * D.Z x (Skew.diagonal i))) 0 ∧
    D.Z (y 0) = D.Z x ∧
    (∀ j, HasDerivAt (fun t ↦ D.Z (y t) j) (graph i (D.Z x) c j) 0) ∧
    (∀ t, Quat.det R (y t) = Quat.det R x * ((‖d t‖:ℂ) / d t)) ∧
    (∀ t v, B.compact (L.τ (path t) v) x =
      (‖d t‖:ℂ)⁻¹ ^ n * B.compact v (y t))

theorem skew_orientation (b : Bool) (x : R.native.K) (i j) :
    reflected b (D.Z x) (i,j) = -reflected b (D.Z x) (j,i) := by
  cases b <;> simp only [reflected,star,D.skew x i j,map_neg,ite_true,Bool.false_eq_true,ite_false]

theorem graph_orientation (b : Bool) (i : Fin n) (Z : Slot (Fin n) → ℂ) (c : ℂ)
    (j : Slot (Fin n)) :
    star b (graph i Z (star b c) j) = graph i (reflected b Z) c j := by
  cases b
  · rfl
  have he : conj (negative i j) = negative i j := by
    simp [negative,basic]
  simp [graph,reflected,star,Variation.cross,he]

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
