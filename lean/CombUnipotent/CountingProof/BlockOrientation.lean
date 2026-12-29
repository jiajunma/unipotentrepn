import CombUnipotent.CountingProof.BlockWedge
import CombUnipotent.CountingProof.DualOrientation

/-! # Orientation of the joined neutral frame
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model (m+n) f V} (A : Triple D)

/-- Compare the ordered frame with the exterior product of the two specified
volumes. The middle block passes an even number of columns. -/
theorem oriented_block (a : Basis (Paired m 0) ℂ (badBlock A))
    (b : Basis (Paired n 0) ℂ (goodBlock A))
    (c : Basis (Fin (2*m)) ℂ (badBlock A)) (d : Basis (Fin (2*n)) ℂ (goodBlock A))
    (ha : ∀ i j, D.B (a i).val (a j).val = standardGram 1 i j)
    (hb : ∀ i j, D.B (b i).val (b j).val = standardGram 1 i j)
    (hc : c.det (a.reindex (orderedPairs m)) = 1)
    (hd : d.det (b.reindex (orderedPairs n)) = 1)
    (v : Fin (2*(m+n)) → V)
    (hv : ∀ F : V [⋀^Fin (2*(m+n))]→ₗ[ℂ] ℂ,
      F (blockVolume A c d ∘ finCongr (Nat.left_distrib 2 m n)) = F v) :
    OrientedBasis D v (blockBasis A a b) := by
  refine ⟨block_form A a b 1 ha hb, fun F ↦ ?_⟩
  let e := finCongr (Nat.left_distrib 2 m n)
  let G := F.domDomCongr e
  let y := (blockBasis A a b).reindex (flagOrder m n)
  have hy : ⇑y ∘ e = ⇑((blockBasis A a b).reindex (orderedPairs (m+n))) := by
    funext i
    simp [y, flagOrder, e, Basis.reindex_apply]
  have h : ⇑y ∘ blockShuffle m n =
      ⇑(blockVolume A (a.reindex (orderedPairs m)) (b.reindex (orderedPairs n))) :=
    funext (shuffle_basis A a b)
  rw [← hy]
  change G y = _
  have hs := G.map_perm y (blockShuffle m n)
  rw [h, blockShuffle_sign, one_smul] at hs
  rw [← hs, blockVolume_change A c _ d _ hc hd]
  exact hv F

end BMSZ.Counting.DualGroup
