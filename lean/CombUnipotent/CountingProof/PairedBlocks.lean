import CombUnipotent.CountingProof.LinearBlocks

/-! # Simultaneous lists with no ambient volume constraint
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

theorem paired_blocks (hl : formKind f ≠ .linear)
    (hv : ¬ (formKind f = .orthogonal ∧ residualDim f = 0)) :
    ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
      Coset (goodBit (m+n) f) x ∧ Coset (1-goodBit (m+n) f) y ∧
      (∀ z, Represents (badTriple A h) B z ↔ Roots.Conjugate (badType f) x z) ∧
      (∀ z, Represents (goodTriple A h) G z ↔ Roots.Conjugate (ambient f) y z) ∧
      ∀ z, Represents A C z ↔ Roots.Conjugate (ambient f) (Fin.append x y) z := by
  have ht := bad_label (m+n) f
  have hu := good_label (m+n) f
  obtain ⟨a, x, ha, hx, hb⟩ := paired_list (badTriple A h) B (by rw [ht.1]; exact hl)
    ht.2.1 (show gramSign (badFamily (m+n) f) = gramSign f by
      exact congrArg (fun k : FormKind ↦ if decide (k = .orthogonal) then (1 : ℂ) else -1) ht.1)
  obtain ⟨b, y, hbs, hy, hg⟩ := paired_list (goodTriple A h) G (by rw [hu.1]; exact hl)
    hu.2.1 (show gramSign (goodFamily (m+n) f) = gramSign f by
      exact congrArg (fun k : FormKind ↦ if decide (k = .orthogonal) then (1 : ℂ) else -1) hu.1)
  rw [ht.2.2.1] at hb
  rw [hu.2.2.1] at hg
  have hx' (i) : A.H.val (a i).val = (pairedWeight x i : ℂ) • (a i).val :=
    congrArg Subtype.val (hx i)
  have hy' (j) : A.H.val (b j).val = (pairedWeight y j : ℂ) • (b j).val :=
    congrArg Subtype.val (hy j)
  obtain ⟨hp,hq⟩ := frame_cosets A a b x y hx' hy'
  let F := CartanFrame.paired (D := D) hl (blockBasis A a b) (block_form A a b _ ha hbs)
  have he : F.Diagonal A.H.val 1 (Fin.append x y) := by
    simpa only [F, CartanFrame.Diagonal, one_mul] using block_diagonal A a b x y hx' hy'
  exact ⟨x, y, hp, hq, hb, hg, represents_iff A (F.compatible_of_no_volume C hv) he⟩

end BMSZ.Counting.DualGroup
