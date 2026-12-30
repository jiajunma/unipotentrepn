import CombUnipotent.LeviExtension.PathSectionIdentity
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Graph-kernel containment is equivalent to the coordinate character formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- Graph-kernel containment is equivalent to the coordinate character formula. -/
theorem path_section_graph (hg : common_section v g) (ht : ∀ r, χ (g r) = τ r) (i : J) : graph_kernel v i ≤ RingHom.ker χ ↔ ∀ y, χ y = τ (v y i) := by
  constructor
  · intro h y
    have hy : y - g (v y i) ∈ graph_kernel v i :=
      path_section_identity v g hg i y
    have hmem := h hy
    change χ (y - g (v y i)) = 0 at hmem
    rw [map_sub, ht (v y i)] at hmem
    exact sub_eq_zero.mp hmem
  · intro h x hx
    change χ x = 0
    rw [h x]
    have hvx : v x i = 0 := graph_kernel_mem.mp hx
    rw [hvx, map_zero]

end BMSZ.Theory.LeviExtension.Effective
