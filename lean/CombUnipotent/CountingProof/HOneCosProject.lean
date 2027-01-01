import CombUnipotent.CountingProof.HOneCosLocate
import CombUnipotent.CountingProof.HOneCosMatrix
import CombUnipotent.CountingProof.HOneCosVanish
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- A nonzero ambient entry is a nonzero integral entry with the same right factor. -/
theorem ambient_block_project [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (g : G) (h : H) (c a : C) (i j : H) (hij : (cosetBasis e d).repr (ambientAction φ (g,h) (cosetBasis e d (c,i))) (a,j) ≠ 0) : ∃ p : H, d.repr (doubleAction H (p,h) (d i)) j ≠ 0 := by
  obtain ⟨z, k, hk⟩ := coset_left_factor e g a
  by_cases hcz : c = z
  · subst z
    refine ⟨k⁻¹, ?_⟩
    rw [← ambient_action_block φ e he d g h a c k hk i j]
    exact hij
  · have hzero := ambient_action_zero φ e he d g h a z k hk c hcz i j
    exact (hij hzero).elim

end BMSZ.Counting.Hecke
