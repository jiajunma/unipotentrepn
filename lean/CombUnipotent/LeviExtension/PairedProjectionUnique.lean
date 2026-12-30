import CombUnipotent.LeviExtension.RelationPairRing
import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.RelationPairValue

/-! # Pairs in D with the same R-coordinate have equal Ω-coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A R Ω : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] {ι : Type}

/-- Pairs in D with the same R-coordinate have equal Ω-coordinates. -/
theorem paired_projection_unique (D : Subalgebra ℂ (R × Ω))
    (h0 : ∀ z : Ω, ((0 : R), z) ∈ D → z = 0) {x : R} {u v : Ω}
    (hu : (x, u) ∈ D) (hv : (x, v) ∈ D) : u = v := by
  apply sub_eq_zero.mp
  apply h0 (u - v)
  simpa using D.sub_mem hu hv

end BMSZ.Theory.LeviExtension.Effective
