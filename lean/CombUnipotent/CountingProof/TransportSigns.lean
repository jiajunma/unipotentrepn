import CombUnipotent.CountingProof.WeylCharacters
import CombUnipotent.Specht.RenameLabel

/-! # Transport of a signed coordinate identity
-/

noncomputable section

namespace BMSZ.Counting.Roots
open Module

open SignedPerm Wreath
open scoped Classical

theorem rename_sends {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (g : SignedPerm I) {x y : I → ℤ} {u v : J → ℤ} (hu : ∀ i, u (e i) = x i) (hv : ∀ i, v (e i) = y i) (h : Sends g x y) :
  Sends (rename e g) u v := by
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [rename_perm e g i, rename_sign e g i, hv (g.π i), hu i]
  exact h i

end BMSZ.Counting.Roots
