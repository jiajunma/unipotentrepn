import CombUnipotent.CountingProof.ParityModels
import CombUnipotent.CountingProof.FrameLists
import CombUnipotent.CountingProof.BlockOrientation

/-! # Reference orientations and the simultaneous linear lists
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

/-- The top wedges in (6.13) must agree when the ambient determinant
condition is active. For an odd orthogonal space the orientation on
the even bad factor is already part of its reference frame. -/
def CompatibleBlocks : Prop :=
  formKind f = .orthogonal → residualDim f = 0 →
    ∃ (c : Basis (Fin (2*m)) ℂ (badBlock A)) (d : Basis (Fin (2*n)) ℂ (goodBlock A))
      (v : Fin (2*(m+n)) → V),
      UnitVolume (badModel A h) c ∧ UnitVolume (goodModel A h) d ∧
      B.Oriented c ∧ G.Oriented d ∧ C.Oriented v ∧
      ∀ F : V [⋀^Fin (2*(m+n))]→ₗ[ℂ] ℂ,
        F (blockVolume A c d ∘ finCongr (Nat.left_distrib 2 m n)) = F v

theorem linear_blocks (hl : formKind f = .linear) :
    ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
      Coset (goodBit (m+n) f) x ∧ Coset (1-goodBit (m+n) f) y ∧
      (∀ z, Represents (badTriple A h) B z ↔ Roots.Conjugate (badType f) x z) ∧
      (∀ z, Represents (goodTriple A h) G z ↔ Roots.Conjugate (ambient f) y z) ∧
      ∀ z, Represents A C z ↔ Roots.Conjugate (ambient f) (Fin.append x y) z := by
  obtain ⟨a, x, hx, hb⟩ := linear_list (badTriple A h) B ((bad_label _ f).1.trans hl)
  obtain ⟨b, y, hy, hg⟩ := linear_list (goodTriple A h) G ((good_label _ f).1.trans hl)
  rw [(bad_label (m+n) f).2.2.1] at hb
  rw [(good_label (m+n) f).2.2.1] at hg
  have hx' (i) : A.H.val (a i).val = (x i : ℂ) • (a i).val := congrArg Subtype.val (hx i)
  have hy' (j) : A.H.val (b j).val = (y j : ℂ) • (b j).val := congrArg Subtype.val (hy j)
  obtain ⟨hp, hq⟩ := block_cosets A x y
    (fun i ↦ ⟨_, (a i).prop, fun h0 ↦ a.ne_zero i (Subtype.ext h0), hx' i⟩)
    (fun j ↦ ⟨_, (b j).prop, fun h0 ↦ b.ne_zero j (Subtype.ext h0), hy' j⟩)
  let F := CartanFrame.linear (D := D) hl (blockVolume A a b)
  have he : F.Diagonal A.H.val 1 (Fin.append x y) := by
    have e := joined_eigenvectors A.H.val (blockSum A) a b x y
    have h1 (i) : blockSum A (a i, 0) = (a i).val := add_zero _
    have h2 (j) : blockSum A (0, b j) = (b j).val := zero_add _
    simpa only [F, CartanFrame.Diagonal, one_mul, blockVolume] using
      e (fun i ↦ by rw [h1]; exact hx' i) (fun j ↦ by rw [h2]; exact hy' j)
  exact ⟨x, y, hp, hq, hb, hg, represents_iff A
    (F.compatible_of_no_volume C (by rw [hl]; simp)) he⟩

end BMSZ.Counting.DualGroup
