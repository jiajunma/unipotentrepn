import CombUnipotent.Symmetric.MarkedSign

/-! # The character of (4.6) with values in the complex units -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv OAI.Saxl MulAction
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) (o : S n)

def imaginaryCharacter : x.bare.stab →* ℂˣ := (x.bare.imSign u).toHomUnits

theorem unique_character :
    ∃! χ : x.bare.stab →* ℂˣ, (∀ k, χ k ^ 2 = 1) ∧
      (∀ k, k.val ∈ x.imaginaryWeyl u → (χ k : ℂ) = signC k.val) ∧
      ∀ k, x.chamber u o k.val → χ k = 1 := by
  refine ⟨x.imaginaryCharacter u, ⟨?_, x.imaginary_sign u, ?_⟩, ?_⟩
  · intro k
    apply Units.ext
    rw [sq]
    exact x.bare.imSign_sq u k
  · intro k h
    exact Units.ext (x.chamber_sign o k u h)
  · rintro χ ⟨hq, hs, ht⟩
    have hr : x.SignRule u o ((Units.coeHom ℂ).comp χ) := by
      refine ⟨fun k ↦ ?_, hs, fun k h ↦ congrArg Units.val (ht k h)⟩
      exact congrArg Units.val ((sq (χ k)).symm.trans (hq k))
    have he := x.imSign_eq u o _ hr
    exact MonoidHom.ext fun k ↦ Units.ext (DFunLike.congr_fun he k)

theorem pullback_character {y : Marked n} {g : S n} (hm : y = g • x) (k : x.stab) :
    (y.imaginaryCharacter u (Subgroup.inclusion y.stab_le
      (stabilizerEquivStabilizer hm k)) : ℂ) = x.imSign u k :=
  x.cross_sign u 1 hm _ (y.imSign_rule u 1) k

end BMSZ.Counting.Symmetric.Marked
