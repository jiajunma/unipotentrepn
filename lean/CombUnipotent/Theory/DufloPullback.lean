import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.Theory.CentralStable

/-! # Coordinate independence of the two full central ideals -/

namespace BMSZ.Theory.TypeAPacket
open BMSZ BMSZ.Theory BMSZ.Theory.TypeAPacket
open BMSZ.Theory.Paper.JAMS.Family (pullCharacter pullCharacter_symm)
open scoped Classical
set_option maxHeartbeats 800000

/-- The ideal over the original full character is recovered by transport. -/
theorem full_pullback {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (d : Duflo B) (u : Duflo A) (χ : Character A) :
  maximal u χ = e.toRingEquiv.mapTwoSidedIdeal.symm (maximal d (pullCharacter e.symm χ)) := by
  have h := maximal_comap e d (pullCharacter e.symm χ)
  rw [pullCharacter_symm] at h
  exact h

/-- Any two presentations give exactly the same ideal over this character. -/
theorem same_pullback {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (d : Duflo B)
    {C : Type} [Ring C] [Algebra ℂ C] (f : A ≃ₐ[ℂ] C) (q : Duflo C) (χ : Character A) :
  e.toRingEquiv.mapTwoSidedIdeal.symm (maximal d (pullCharacter e.symm χ)) =
      f.toRingEquiv.mapTwoSidedIdeal.symm (maximal q (pullCharacter f.symm χ)) := by
  have h₁ := maximal_comap e d (pullCharacter e.symm χ)
  rw [pullCharacter_symm] at h₁
  have h₂ := maximal_comap f q (pullCharacter f.symm χ)
  rw [pullCharacter_symm] at h₂
  exact h₁.symm.trans h₂

/-- Use both extensions before passing to the invariant character. -/
theorem core_pullback {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (d : Duflo B)
    {Z : Type} (F : Central.Extension A Z) (u : Duflo A) (χ : Character A) :
  F.core u χ =
      e.toRingEquiv.mapTwoSidedIdeal.symm (maximal d (pullCharacter e.symm χ)) ⊓
      e.toRingEquiv.mapTwoSidedIdeal.symm (maximal d (pullCharacter e.symm (F.other χ))) := by
  have h₁ := maximal_comap e d (pullCharacter e.symm χ)
  have h₂ := maximal_comap e d (pullCharacter e.symm (F.other χ))
  rw [pullCharacter_symm] at h₁ h₂
  exact congrArg₂ (· ⊓ ·) h₁ h₂

end BMSZ.Theory.TypeAPacket
