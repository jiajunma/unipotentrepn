import CombUnipotent.Orbit.Eigenflag.PointedAgreement

/-! # Determination by ordinary elements for maps from completions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B D : Type*} [Field K] [CommRing A] [CommRing B] [CommRing D]
  [Algebra K A] [Algebra K B] [Algebra K D]
  {p : B →ₐ[K] K} {f : A →ₐ[K] B} {u v : B →ₐ[K] D} {J : Ideal D} {n : ℕ}

open AdicCompletion

variable {I : Ideal A} {g l : AdicCompletion I A →ₐ[K] D}

/-- A pointed map takes every order of the extended ideal
to the corresponding order of the target. -/
theorem completed_point_order (hg : ∀ a ∈ I, g (of _ _ a) ∈ J)
    {z : AdicCompletion I A} (hz : z ∈ (I.map (algebraMap A (AdicCompletion I A)))^n) :
    g z ∈ J^n := by
  have he : I.map (algebraMap A (AdicCompletion I A)) ≤ J.comap g.toRingHom :=
    Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ hg a ha)
  have hp := Ideal.mem_map_of_mem g.toRingHom hz
  rw [Ideal.map_pow] at hp
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr he) n hp

/-- Agreement on ordinary elements suffices for pointed maps
from a completion to a separated target. -/
theorem completed_point_agreement [IsHausdorff J D] (hi : I.FG)
    (hg : ∀ a ∈ I, g (of _ _ a) ∈ J) (hl : ∀ a ∈ I, l (of _ _ a) ∈ J)
    (he : ∀ a, g (of _ _ a) = l (of _ _ a)) : g = l := by
  apply AlgHom.ext
  intro z
  apply equal_of_all_orders (J := J)
  intro n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n z)
  have hz : z - of I A a ∈ (I.map (algebraMap A (AdicCompletion I A)))^n := by
    rw [completion_zero hi, map_sub, evalₐ_of, ha, sub_self]
  have h := Ideal.sub_mem _ (completed_point_order hg hz) (completed_point_order hl hz)
  rwa [map_sub,map_sub,he,sub_sub_sub_cancel_right] at h

end BMSZ.Orbit.Eigenflag
