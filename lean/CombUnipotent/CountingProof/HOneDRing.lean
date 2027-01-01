import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDNormalize

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Duality after a ring homomorphism. -/
theorem canonical_dual_map [Fintype W] {b : W} (hb : cs.IsLongest b) {R : Type*} [CommRing R] (φ : Scalars →+* R) (y u : W) :
    (∑ x : W, φ (lengthSign cs u * lengthSign cs x * canonical cs y x * canonical cs (b * u) (b * x))) =
      if y = u then (1 : R) else 0 := by
  rw [← map_sum, canonical_dual_identity cs hb]
  by_cases h : y = u <;> simp [h]

end BMSZ.Counting.Hecke
