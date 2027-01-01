import CombUnipotent.CountingProof.HOneCosChoose
import CombUnipotent.CountingProof.HOneCosMatrix
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Every integral matrix block is realized between two specified copies. -/
theorem ambient_block_realize [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (p : H) : ∃ g : G, ∀ h i j : H, (cosetBasis e d).repr (ambientAction φ (g,h) (cosetBasis e d (c,i))) (a,j) = d.repr (doubleAction H (p,h) (d i)) j := by
  refine ⟨e (a, 1) * φ p * (e (c, 1))⁻¹, ?_⟩
  intro h i j
  simpa only [inv_inv] using
    (ambient_action_block φ e he d
      (e (a, 1) * φ p * (e (c, 1))⁻¹) h a c p⁻¹
      (coset_left_choice φ e he a c p) i j)

end BMSZ.Counting.Hecke
