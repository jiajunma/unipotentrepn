import CombUnipotent.CountingProof.AppendWeyl
import CombUnipotent.CountingProof.BlockChoices
import CombUnipotent.CountingProof.BlockRanks

/-! # Counting Lemma 6.6 on the original dual group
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

/-- Counting v4, Lemma 6.6. The weights are doubled to keep the lists
integral. The adjoint orbit comparison in `Represents` uses the halves.
The hypotheses allow either dominant good choice for the metaplectic group. -/
theorem lemma_6_6 (hm : CompatibleBlocks A h B G C) {x : Fin m → ℤ} {y : Fin n → ℤ}
    (hb : Represents (badTriple A h) B x) (hg : Represents (goodTriple A h) G y)
    (hx : Chamber (badType f) (· < ·) x) (hy : Chamber (goodIntegral f) (· < ·) y) :
    Dominant (ambient f) (· < ·) (Fin.append x y) ∧ Represents A C (Fin.append x y) := by
  obtain ⟨u, v, hu, hv, eb, eg, ec⟩ := simultaneous_lists A h B G C hm
  have t := Roots.lemma_6_6 f (m+n) hu hv ((eb x).mp hb) ((eg y).mp hg) hx hy
  exact ⟨append_dominant t.1, (ec _).mpr (append_conjugate t.2)⟩

/-- The compatible frame and both dominant block representatives exist
for any two prescribed reference frames. -/
theorem dominant_neutral_exists :
    ∃ (F : CartanFrame D) (x : Fin m → ℤ) (y : Fin n → ℤ),
      CompatibleBlocks A h B G F ∧
      Represents (badTriple A h) B x ∧ Chamber (badType f) (· < ·) x ∧
      Represents (goodTriple A h) G y ∧ Chamber (goodIntegral f) (· < ·) y ∧
      Dominant (ambient f) (· < ·) (Fin.append x y) ∧ Represents A F (Fin.append x y) := by
  obtain ⟨F, hF⟩ := compatible_blocks_exists A h B G
  obtain ⟨x, y, hb, hx, hg, hy⟩ := block_choice_exists A h B G
  exact ⟨F, x, y, hF, hb, hx, hg, hy, lemma_6_6 A h B G F hF hb hg hx hy⟩

end BMSZ.Counting.DualGroup
