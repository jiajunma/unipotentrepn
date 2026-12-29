import CombUnipotent.CountingProof.SimultaneousLists

/-! # Realizing the exterior product of two chosen reference frames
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

theorem paired_coordinates (hn : formKind f ≠ .linear) {d : ℕ} (hd : residualDim f = d)
    (a : Basis (Paired (m+n) d) ℂ V)
    (ha : ∀ i j, D.B (a i) (a j) = standardGram (gramSign f) i j) :
    ∃ F : CartanFrame D, ∀ (z : Fin (m+n) → ℤ) i,
      (F.element z).val (a i) = (pairedWeight z i : ℂ) • a i := by
  subst d
  refine ⟨.paired hn a ha, fun z ↦ ?_⟩
  simpa only [CartanFrame.Diagonal, one_mul] using
    (CartanFrame.paired hn a ha).diagonal_element z

/-- The reference frames on the two factors can be prescribed independently. -/
theorem compatible_blocks_exists : ∃ F : CartanFrame D, CompatibleBlocks A h B G F := by
  by_cases ho : formKind f = .orthogonal ∧ residualDim f = 0
  · obtain ⟨c, hc, hB⟩ := B.volume ((bad_label _ f).1.trans ho.1) (bad_label _ f).2.1
    obtain ⟨d, hd, hG⟩ := G.volume ((good_label _ f).1.trans ho.1)
      ((good_label _ f).2.1.trans ho.2)
    obtain ⟨a, ha, hax⟩ := hB
    obtain ⟨b, hb, hby⟩ := hG
    let v := blockVolume A c d ∘ finCongr (Nat.left_distrib 2 m n)
    have hv := oriented_block A a b c d ha.1 hb.1
      ((wedge_iff c _).mp ha.2) ((wedge_iff d _).mp hb.2) v (fun _ ↦ rfl)
    obtain ⟨F, he⟩ := paired_coordinates (D := D) (by rw [ho.1]; decide) ho.2
      (blockBasis A a b) (by
        rw [show gramSign f = 1 by simp [gramSign, isOrthogonal, ho.1]]
        exact hv.1)
    exact ⟨F, fun _ _ ↦ ⟨c, d, v, hc, hd, ⟨a, ha, hax⟩, ⟨b, hb, hby⟩, ⟨_, hv, he⟩, fun _ ↦ rfl⟩⟩
  obtain ⟨F, _⟩ := triple_cartan A
  exact ⟨F, fun h₁ h₂ ↦ (ho ⟨h₁,h₂⟩).elim⟩

end BMSZ.Counting.DualGroup
