import CombUnipotent.Theory.SiegelPowersExcluded
import CombUnipotent.Theory.SiegelTypesModels

/-! # The same genuine determinant line for all upper signatures -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers.Signatures
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {R : ClassicalGroup}

/-- Multiplication and the action on the central kernel determine the
genuine square root, independently of the chosen realization. -/
theorem genuine (h : R.sig.kind = .M)
    (a b : Standard R.native.defining) (k : R.native.K) :
    a.line.value k.val = b.line.value k.val := by
  obtain ⟨z,u,hz,hu,he⟩ := a.line.square_deck (.inr (.inl h)) a.onto k.prop
  have hh := (Kernel.compact _).mul_mem hu hu
  have hz' : a.line.value z = b.line.value z := by
    by_cases hn : z = 1
    · rw [hn,a.line.one,b.line.one]
    rw [a.line.deck h hz hn,b.line.deck h hz hn]
  rw [he,a.line.mul _ (ker_compact hz) _ hh,b.line.mul _ (ker_compact hz) _ hh,hz',
    a.line.mul _ hu _ hu,b.line.mul _ hu _ hu,← sq,← sq,
    a.line.square h _ hu,b.line.square h _ hu]

/-- Reverse a relation of two unitary characters without selecting a
branch of the argument of the determinant. -/
theorem flip {x y z : ℂ} {t : ℕ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : x = z ^ t * y) : y = (conj z) ^ t * x := by
  have h₁ : conj x * x = 1 := by rw [Complex.conj_mul',hx]; simp
  have h₂ : y * conj y = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hy]; simp
  calc
    y = y * (conj x * x) := by rw [h₁,mul_one]
    _ = y * ((conj z ^ t * conj y) * x) := by rw [congrArg (conj : ℂ → ℂ) h,map_mul,map_pow]
    _ = (y * conj y) * (conj z ^ t * x) := by ring
    _ = _ := by rw [h₂,one_mul]

end BMSZ.Theory.SiegelPowers.Signatures
