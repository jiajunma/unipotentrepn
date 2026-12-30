import CombUnipotent.LeviExtension.CompletedPathImage
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Agreement on canonical images determines the completed maps -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- Agreement on canonical images determines the completed maps. -/
theorem completed_path_unique [IsHausdorff J D] (hi : I.FG) (h : I.map f.toRingHom ≤ J) (u w : AdicCompletion I A →ₐ[K] D) (hu : ∀ a, u (of I A a) = f a) (hw : ∀ a, w (of I A a) = f a) : u = w := by
  apply completed_point_agreement (I := I) (J := J) (hi := hi) (g := u) (l := w)
  · exact completed_path_image I J f h u hu
  · exact completed_path_image I J f h w hw
  · intro a
    exact (hu a).trans (hw a).symm

end BMSZ.Theory.LeviExtension.Effective
