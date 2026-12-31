import CombUnipotent.LeviExtension.GeometricFibreContraction
import CombUnipotent.LeviExtension.GeometricFibreIdeal
import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # A prime above the geometric fibre contracts to P -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- A prime above the geometric fibre contracts to P. -/
theorem geometric_fibre_prime
    (hd : ∀ a : A, x a ≠ 0 → ∃ w : B →ₐ[ℂ] ℂ,
      (∀ t : A, x t = 0 → w (f t) = 0) ∧ w (f a) ≠ 0) :
    ∃ Q : Ideal B, Q.IsPrime ∧
      Q.comap f.toRingHom = RingHom.ker x.toRingHom := by
  haveI hPprime : (RingHom.ker x.toRingHom).IsPrime :=
    RingHom.ker_isPrime x.toRingHom
  have hc : (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)).comap f.toRingHom ≤
      RingHom.ker x.toRingHom :=
    geometric_fibre_contraction f x hd
  have hPI : RingHom.ker x.toRingHom ≤
      (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)).comap f.toRingHom :=
    geometric_fibre_ideal f x
  have hIc : (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)).comap f.toRingHom =
      RingHom.ker x.toRingHom :=
    le_antisymm hc hPI
  obtain ⟨Q, hIQ, hQprime, hQc⟩ := Ideal.exists_ideal_comap_le_prime
    (RingHom.ker x.toRingHom) (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)) hc
  refine ⟨Q, hQprime, ?_⟩
  apply le_antisymm hQc
  intro a₀ ha₀
  have ha₀' : a₀ ∈ (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)).comap f.toRingHom := by
    rw [hIc]
    exact ha₀
  have hfa : f a₀ ∈ Ideal.map f.toRingHom (RingHom.ker x.toRingHom) := by
    rwa [Ideal.mem_comap] at ha₀'
  have hQmem := hIQ hfa
  rw [Ideal.mem_comap]
  exact hQmem

end BMSZ.Theory.LeviExtension.Effective
