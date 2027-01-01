import CombUnipotent.CountingProof.HOneCosRepr
import CombUnipotent.CountingProof.HOneCosSlice
import CombUnipotent.CountingProof.HOneCosOff
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- All other source cosets contribute zero to this target block. -/
theorem ambient_action_zero [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (g : G) (h : H) (a c : C) (k : H) (hk : g⁻¹ * e (a,1) = e (c,k)) (z : C) (hz : z ≠ c) (i j : H) :
  (cosetBasis e d).repr (ambientAction φ (g,h) (cosetBasis e d (z,i))) (a,j) = 0 := by
  rw [cosetBasis_repr, cosetSlice_action φ e he g h a c k hk,
    cosetBasis_other e d z c i hz]
  simp

end BMSZ.Counting.Hecke
