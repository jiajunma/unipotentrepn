import CombUnipotent.Orbit.Eigenflag.CompleteTarget
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Localization preserves the quotients at a point -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K R A B : Type*} [Field K] [CommRing R] [CommRing A] [CommRing B]
/-- Localizing away from a maximal ideal preserves the quotient
by each power. This also covers the zeroth power. -/
theorem localization_mod_powers (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A]
    (I : Ideal R) [I.IsMaximal] (h : ∀ x ∈ M, x ∉ I) :
    agrees_mod_powers I (algebraMap R A) := by
  constructor
  · intro n a ha
    rw [← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff M] at ha
    obtain ⟨s, hs, hsa⟩ := ha
    exact (Ideal.IsMaximal.mul_mem_pow I hsa).resolve_left (h s hs)
  · intro n y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj M a
    change a * algebraMap R A s.val = algebraMap R A b at hs
    obtain ⟨v,hv⟩ := (Ideal.Quotient.isUnit_mk_pow_of_notMem I (n := n)
      (h s.val s.prop)).exists_right_inv
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq] at hv
    let q := Ideal.Quotient.mk (I.map (algebraMap R A) ^ n)
    have he : q (algebraMap R A (s.val * c)) = 1 := by
      rw [← map_one (q.comp (algebraMap R A)), RingHom.comp_apply]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hv
    refine ⟨b*c, ?_⟩
    change q (algebraMap R A (b*c)) = q a
    rw [map_mul, ← hs, mul_assoc, ← map_mul, map_mul q, he, mul_one]

end BMSZ.Orbit.Eigenflag
