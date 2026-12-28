import CombUnipotent.Theory.SiegelTypesSign

/-! # Multiplicity one of every compact character in scalar sections -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)
open SiegelSeed Diagonal.Forms
variable {i : Cases s xs} {u : F.Coordinates i} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L) {ω : R.native.K →* ℂ}
  {x y : L.X} (hx : ∀ a : R.native.K, L.τ a.val x = ω a • x)
  (hy : ∀ a : R.native.K, L.τ a.val y = ω a • y)

include hx

theorem value (a : R.native.K) : B.compact x a = ω a * B.compact x 1 := by
  rw [← B.translate,Subgroup.subtype_apply,hx,map_smul,smul_apply,smul_eq_mul]

theorem detects (hn : x ≠ 0) : B.compact x 1 ≠ 0 := by
  intro h
  apply hn
  apply B.inj
  ext1 a
  rw [value B hx,h,mul_zero,map_zero]
  rfl

include B in
theorem inducing (hn : x ≠ 0) (t : u.frame.native.large) (ht : t.val ∈ R.native.K) :
    u.frame.native.char ψ t = ω ⟨t.val,ht⟩ := by
  apply mul_right_cancel₀ (detects B hx hn)
  rw [← B.formula,map_one R.native.K.subtype,mul_one,← value B hx]
  exact B.translate x ⟨t.val,ht⟩

include hy in
theorem line (hn : x ≠ 0) :
    y = (B.compact y 1 / B.compact x 1) • x := by
  apply B.inj
  ext1 a
  rw [value B hy,map_smul,smul_apply,smul_eq_mul,value B hx a,
    mul_left_comm,div_mul_cancel₀ _ (detects B hx hn)]

end BMSZ.Theory.SiegelTypes
