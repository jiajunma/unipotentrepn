import CombUnipotent.Symmetric.MarkedCrossOrdinary
import CombUnipotent.Symmetric.MarkedGenuine

/-! # Cross action on the determinant cover and its descent to ordinary characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Genuine
open Roots Det

variable {n p : ℕ} {x : Marked n} {C : Fin n → Fin n → Prop} {w : Fin n → ℤ}
  {a b c : S n}

def cross (hw : Coset p w) (b : S n) (γ : x.Genuine (x.baseWeight true C w a)) :
    x.Genuine (x.baseWeight true C w b) where
  atWeight β := γ.atWeight (x.offset true C w a b + β)
  genuine β := γ.genuine _
  translated ν β := by rw [← add_assoc, γ.translated]
  differential β := by
    have hd := γ.differential (x.offset true C w a b + β)
    rw [offset_weight hw] at hd
    exact hd

theorem cross_formula (hw : Coset p w) (b : S n) (γ : x.Genuine (x.baseWeight true C w a))
    (ν : Fin n → ℤ) :
    (cross hw b γ).atWeight (arrange b ν) = γ.atWeight (arrange a ν) *
      (x.latticeChar true (x.crossExponent true C w a b ν)).comp (project x) := by
  rw [← γ.translated, exponent_at]
  rfl

theorem deflate_cross (hw : Coset p w) (b : S n) (γ : x.Genuine (x.baseWeight true C w a))
    (ν : Fin n → ℤ) :
    (deflate (cross hw b γ)).atWeight (arrange b ν) =
      (deflate γ).atWeight (arrange a ν) * x.latticeChar true (x.crossExponent true C w a b ν) := by
  rw [← (deflate γ).translated, exponent_at]
  rfl

theorem cross_self (hw : Coset p w) (γ : x.Genuine (x.baseWeight true C w a)) :
    cross hw a γ = γ := by
  apply Genuine.ext
  intro ν
  simp [cross, offset_self]

theorem cross_mul (hw : Coset p w) (b c : S n) (γ : x.Genuine (x.baseWeight true C w a)) :
    cross hw c (cross hw b γ) = cross hw c γ := by
  apply Genuine.ext
  intro ν
  simp only [cross, ← add_assoc, x.offset_add true C w a b c hw]

end BMSZ.Counting.Symmetric.Marked.Genuine
