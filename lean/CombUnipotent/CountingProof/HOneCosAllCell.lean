import CombUnipotent.CountingProof.HOneCosAllPath
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The product cell contains every copy of the integral cell. -/
theorem ambient_product_cell_iff [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c a : C) (i j : H) : (a,j) ∈ Wall.cell (ambientAction φ) (cosetBasis e d) (c,i) ↔ j ∈ Wall.cell (doubleAction H) d i := by
  change (Wall.reach (ambientAction φ) (cosetBasis e d) (c, i) (a, j) ∧
      Wall.reach (ambientAction φ) (cosetBasis e d) (a, j) (c, i)) ↔
    (Wall.reach (doubleAction H) d i j ∧ Wall.reach (doubleAction H) d j i)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(ambient_product_path_iff φ e he d c a i j).mp h₁,
      (ambient_product_path_iff φ e he d a c j i).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(ambient_product_path_iff φ e he d c a i j).mpr h₁,
      (ambient_product_path_iff φ e he d a c j i).mpr h₂⟩

end BMSZ.Counting.Hecke
