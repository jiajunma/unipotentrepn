import CombUnipotent.CountingProof.FrameProduct
import CombUnipotent.CountingProof.ChamberChoice

/-! # Dominant choices for the actual two half-neutral classes
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model (m+n) f V} (A : Triple D) (h : BlockRanks A m n)
  (B : CartanFrame (badModel A h)) (G : CartanFrame (goodModel A h)) (C : CartanFrame D)

/-- The bad block has exactly one dominant representative. The good block
also has one except in positive metaplectic rank, where it has two. -/
theorem block_choices :
    (∃! x : Fin m → ℤ, Represents (badTriple A h) B x ∧ Chamber (badType f) (· < ·) x) ∧
    (f ≠ .classical .M →
      ∃! y : Fin n → ℤ, Represents (goodTriple A h) G y ∧ Chamber (goodIntegral f) (· < ·) y) ∧
    (f = .classical .M →
      Nat.card {y : Fin n → ℤ // Represents (goodTriple A h) G y ∧
        Chamber (goodIntegral f) (· < ·) y} = if n = 0 then 1 else 2) := by
  obtain ⟨F, hF⟩ := compatible_blocks_exists A h B G
  obtain ⟨x, y, _, hy, hb, hg, _⟩ := simultaneous_lists A h B G F hF
  have eb : Represents (badTriple A h) B = Roots.Conjugate (badType f) x :=
    funext fun z ↦ propext (hb z)
  have eg : Represents (goodTriple A h) G = Roots.Conjugate (ambient f) y :=
    funext fun z ↦ propext (hg z)
  rw [eb, eg]
  refine ⟨unique_representative _ _, ?_, ?_⟩
  · intro hv
    have hi : goodIntegral f = ambient f := by
      cases f with
      | classical s => cases s <;> first | rfl | contradiction
      | _ => rfl
    rw [hi]
    exact unique_representative _ _
  · intro hv
    subst f
    exact meta_choices (show Coset 1 y from hy)

theorem block_choice_exists :
    ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
      Represents (badTriple A h) B x ∧ Chamber (badType f) (· < ·) x ∧
      Represents (goodTriple A h) G y ∧ Chamber (goodIntegral f) (· < ·) y := by
  obtain ⟨F, hF⟩ := compatible_blocks_exists A h B G
  obtain ⟨x, y, hx, hy, hb, hg, _⟩ := simultaneous_lists A h B G F hF
  have hd := (choose_spec f (m+n) hx hy).1
  let u := representative (badType f) x
  let v := representative (ambient f) y
  have hc := (lemma_6_6_dominant f (m+n) (R := (· < ·)) (S := (· < ·))
    ((representative_conjugate (badType f) x).coset hx)
    ((representative_conjugate (ambient f) y).coset hy)).mp hd
  exact ⟨u, v, (hb u).mpr (representative_conjugate _ _), hc.1,
    (hg v).mpr (representative_conjugate _ _), hc.2⟩

end BMSZ.Counting.DualGroup
