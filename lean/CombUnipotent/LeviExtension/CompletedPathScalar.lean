import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # A completed ring hom compatible with canonical images agrees on scalars -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- A completed ring hom compatible with canonical images agrees on scalars. -/
theorem completed_path_scalar (r : AdicCompletion I A →+* D) (hr : ∀ a, r (of I A a) = f a) : ∀ c : K, r (algebraMap K (AdicCompletion I A) c) = algebraMap K D c := by
  intro c
  rw [AdicCompletion.algebraMap_apply, hr]
  exact f.commutes c

end BMSZ.Theory.LeviExtension.Effective
