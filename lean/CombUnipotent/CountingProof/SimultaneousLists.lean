import CombUnipotent.CountingProof.PairedBlocks

/-! # The simultaneous half-neutral lists in all ten families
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

open BMSZ.Orbit.Orientation

/-- Compare all three oriented diagonal lists with their specified
top wedges before passing to conjugacy classes. -/
theorem orthogonal_blocks (ho : formKind f = .orthogonal) (hd : residualDim f = 0)
    (hm : CompatibleBlocks A h B G C) :
    ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
      Coset (goodBit (m+n) f) x ∧ Coset (1-goodBit (m+n) f) y ∧
      (∀ z, Represents (badTriple A h) B z ↔ Roots.Conjugate (badType f) x z) ∧
      (∀ z, Represents (goodTriple A h) G z ↔ Roots.Conjugate (ambient f) y z) ∧
      ∀ z, Represents A C z ↔ Roots.Conjugate (ambient f) (Fin.append x y) z := by
  obtain ⟨c, d, v, hc, hd', hB, hG, hC, hv⟩ := hm ho hd
  have ht := bad_label (m+n) f
  have hu := good_label (m+n) f
  have hbo := ht.1.trans ho
  have hgo := hu.1.trans ho
  have hgd := hu.2.1.trans hd
  obtain ⟨a, x, ha, hx, _⟩ := oriented_triple hbo ht.2.1 c hc (badTriple A h)
  obtain ⟨b, y, hb, hy, _⟩ := oriented_triple hgo hgd d hd' (goodTriple A h)
  have hba := oriented_represents (badTriple A h) hbo ht.2.1 hB ha hx
  have hga := oriented_represents (goodTriple A h) hgo hgd hG hb hy
  rw [ht.2.2.1] at hba
  rw [hu.2.2.1] at hga
  have hx' (i) : A.H.val (a i).val = (pairedWeight x i : ℂ) • (a i).val :=
    congrArg Subtype.val (hx i)
  have hy' (j) : A.H.val (b j).val = (pairedWeight y j : ℂ) • (b j).val :=
    congrArg Subtype.val (hy j)
  obtain ⟨hp, hq⟩ := frame_cosets A a b x y hx' hy'
  have hor := oriented_block A a b c d ha.1 hb.1
    ((wedge_iff c _).mp ha.2) ((wedge_iff d _).mp hb.2) v hv
  exact ⟨x, y, hp, hq, hba, hga, oriented_represents A ho hd hC hor
    (block_diagonal A a b x y hx' hy')⟩

/-- The two initial representatives can be chosen simultaneously.
The three equivalences quantify over all candidate coordinates. -/
theorem simultaneous_lists (hm : CompatibleBlocks A h B G C) :
    ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
      Coset (goodBit (m+n) f) x ∧ Coset (1-goodBit (m+n) f) y ∧
      (∀ z, Represents (badTriple A h) B z ↔ Roots.Conjugate (badType f) x z) ∧
      (∀ z, Represents (goodTriple A h) G z ↔ Roots.Conjugate (ambient f) y z) ∧
      ∀ z, Represents A C z ↔ Roots.Conjugate (ambient f) (Fin.append x y) z := by
  by_cases hl : formKind f = .linear
  · exact linear_blocks A h B G C hl
  by_cases hv : formKind f = .orthogonal ∧ residualDim f = 0
  · exact orthogonal_blocks A h B G C hv.1 hv.2 hm
  exact paired_blocks A h B G C hl hv

end BMSZ.Counting.DualGroup
