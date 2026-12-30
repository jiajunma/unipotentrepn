import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal
import CombUnipotent.Orbit.Eigenflag.CompletedPointAgreement
import CombUnipotent.Orbit.Eigenflag.QuotientComplete

/-! # Detecting equations of the fixed locus on a dense algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {I : Ideal A} [IsNoetherianRing (AdicCompletion I A)]

/-- To impose the fixed equations on a Noetherian completion it suffices
to impose them on the original algebra. The quotient by the proposed
ideal is already separated, with no closure or radical operation. -/
theorem complete_differences (hi : I.FG)
    (e : AdicCompletion I A →ₐ[K] AdicCompletion I A) (J : Ideal (AdicCompletion I A))
    (h : ∀ a, of I A a - e (of I A a) ∈ J) :
    difference_ideal e.toRingHom ≤ J := by
  let B := AdicCompletion I A
  let L := I.map (algebraMap A B)
  have : IsAdicComplete L B :=
    (IsAdicComplete.map_algebraMap_iff I _).mpr (AdicCompletion.isAdicComplete hi)
  have := quotient_complete L J
  let f := Ideal.Quotient.mkₐ K J
  have hf (a : A) : f (of I A a) = (f.comp e) (of I A a) :=
    Ideal.Quotient.eq.mpr (h a)
  have hp (a : A) (ha : a ∈ I) :
      f (of I A a) ∈ L.map (Ideal.Quotient.mk J) :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
  have he : f = f.comp e := by
    apply completed_point_agreement hi hp _ hf
    intro a ha
    rw [← hf]
    exact hp a ha
  apply difference_le.mpr
  intro x
  exact Ideal.Quotient.eq.mp (show f x = f (e x) from DFunLike.congr_fun he x)

end BMSZ.Orbit.Eigenflag
