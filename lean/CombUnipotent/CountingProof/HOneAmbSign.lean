import CombUnipotent.CountingProof.HOneAmbOrder
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

universe u
variable {B : Type u} {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M H)

/-- The integral sign reverses the witness order on the actual ambient components. -/
theorem ambient_order_sign [FiniteDimensional ℂ V] [FiniteDimensional ℂ Z] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) {b : H} (hb : cs.IsLongest b) (X : Representation ℂ H V) (Y : Representation ℂ H Z) : ambientOrder φ e (simpleBasis cs hb) X Y ↔ ambientOrder φ e (simpleBasis cs hb) (twist (lengthCharacter cs) Y) (twist (lengthCharacter cs) X) := by
  exact (ambient_order_iff φ e he (simpleBasis cs hb) X Y).trans
    ((sign_constituent_order cs hb X Y).trans
      (ambient_order_iff φ e he (simpleBasis cs hb)
        (twist (lengthCharacter cs) Y) (twist (lengthCharacter cs) X)).symm)

end BMSZ.Counting.Hecke
