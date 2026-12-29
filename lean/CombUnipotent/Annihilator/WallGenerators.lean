import CombUnipotent.Annihilator.WallDescent
import CombUnipotent.Annihilator.WallGeneration

/-! # Generation by simple reflections
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem generated_step (K : Subgroup (Equiv.Perm X)) (x : X) (a : I) (ha : S.Simple a)
    (haK : S.act a ∈ K)
    (hstep : ∀ b, S.val b (S.act a x) < 0 → S.act b ∈ K)
    (b : I) (hb : S.val b x < 0) :
  S.act b ∈ K := by
  by_cases hba : b = a
  · subst b
    exact haK
  · have hp := ha b hba
    have ht := S.transport a b (S.act a x)
    rw [S.twice a x] at ht
    have hneg : S.val (S.pull a b) (S.act a x) < 0 := by
      by_contra h
      have hnon : 0 ≤ S.val (S.pull a b) (S.act a x) := not_lt.mp h
      have hmul := mul_nonneg (le_of_lt hp) hnon
      rw [← ht] at hmul
      linarith
    have h₁ : S.act (S.pull a b) ∈ K := hstep _ hneg
    have h₂ : S.act b * S.act a ∈ K := by
      rw [S.conjugate a b]
      exact K.mul_mem haK h₁
    have h₃ : S.act b * S.act a * (S.act a)⁻¹ ∈ K :=
      K.mul_mem h₂ (K.inv_mem haK)
    simpa using h₃

end BMSZ.Counting.Continuation.AV.WallSystem
