import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairInv
import CombUnipotent.CountingProof.HOnePLeftAdjoint
import CombUnipotent.CountingProof.HOnePInverseRight
import CombUnipotent.CountingProof.HOneRLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A right simple operator is self-adjoint. -/
theorem pairing_right (i : B) (f g : Regular W) :
    pairing W (actRight cs i f) g = pairing W f (actRight cs i g) := by
  obtain ⟨v, rfl⟩ := (invertIndex W).surjective f
  calc
    pairing W (actRight cs i (invertIndex W v)) g =
        pairing W (invertIndex W (actLeft cs i v)) g := by
      rw [invertIndex_left]
    _ = pairing W (actLeft cs i v) (invertIndex W g) :=
      pairing_invertIndex (actLeft cs i v) g
    _ = pairing W v (actLeft cs i (invertIndex W g)) :=
      pairing_left cs i v (invertIndex W g)
    _ = pairing W v (invertIndex W (actRight cs i g)) := by
      rw [invertIndex_right]
    _ = pairing W (invertIndex W v) (actRight cs i g) :=
      (pairing_invertIndex v (actRight cs i g)).symm

end BMSZ.Counting.Hecke
