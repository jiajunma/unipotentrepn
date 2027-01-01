import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HOneCosSlice
import CombUnipotent.CountingProof.HOneCosSelf
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Read the block of an ambient group element on its source coset. -/
theorem ambient_action_block [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (g : G) (h : H) (a c : C) (k : H) (hk : g⁻¹ * e (a,1) = e (c,k)) (i j : H) : (cosetBasis e d).repr (ambientAction φ (g,h) (cosetBasis e d (c,i))) (a,j) = d.repr (doubleAction H (k⁻¹,h) (d i)) j := by
  rw [cosetBasis_repr e d]
  rw [cosetSlice_action φ e he g h a c k hk]
  rw [cosetBasis_same e d c i]

end BMSZ.Counting.Hecke
