import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # The path section difference lies in the specified graph kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- The path section difference lies in the specified graph kernel. -/
theorem path_section_identity (hg : common_section v g) (i : J) (y : B) : y - g (v y i) ∈ graph_kernel v i := by
  rw [graph_kernel_mem]
  simp only [map_sub, Pi.sub_apply]
  rw [hg (v y i) i, sub_self]

end BMSZ.Theory.LeviExtension.Effective
