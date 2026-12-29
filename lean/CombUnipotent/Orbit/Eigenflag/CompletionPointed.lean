import CombUnipotent.Orbit.Eigenflag.CompletedPointAgreement

/-! # Automatic pointedness of maps from adic completions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open AdicCompletion

variable {K A D : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing D] [Algebra K D] {I : Ideal A}

/-- A map from an adic completion into an algebra with a rational
point automatically carries the original ideal into the point ideal.
It suffices that the defining ideal be finitely generated. -/
theorem completion_pointed (h : I.FG) (p : D →ₐ[K] K)
    (f : AdicCompletion I A →ₐ[K] D) (x : A) (hx : x ∈ I) :
    f (of I A x) ∈ RingHom.ker p.toRingHom := by
  let J := I.map (algebraMap A (AdicCompletion I A))
  have : IsAdicComplete J (AdicCompletion I A) :=
    (IsAdicComplete.map_algebraMap_iff I _).mpr (AdicCompletion.isAdicComplete h)
  have : (RingHom.ker (p.comp f).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c ↦ ⟨algebraMap K _ c,(p.comp f).commutes c⟩)
  have hj : J ≤ RingHom.ker (p.comp f).toRingHom :=
    (IsAdicComplete.le_jacobson J).trans (Ring.jacobson_le_of_isMaximal _)
  exact hj (Ideal.mem_map_of_mem _ hx)

end BMSZ.Orbit.Eigenflag
