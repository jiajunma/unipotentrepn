import CombUnipotent.Homogeneous.GenericLift
import Mathlib.RingTheory.Localization.InvSubmonoid

/-! # Simultaneous equations and a nonvanishing condition under specialization -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]

variable [Algebra K A] [Algebra.FiniteType K A] [IsAlgClosed K] [Algebra K L]

theorem specialize_ne (φ : A →ₐ[K] L) {a : A} (ha : φ a ≠ 0) :
    ∃ ψ : A →ₐ[K] K, ψ a ≠ 0 := by
  let T := Localization.Away a
  let e : T →ₐ[K] L :=
    IsLocalization.Away.liftAlgHom a (f := φ) (isUnit_iff_ne_zero.mpr ha)
  have : Nontrivial T := RingHom.domain_nontrivial e.toRingHom
  have : Algebra.FiniteType K T := Algebra.FiniteType.trans (S := A) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers a) T)
  obtain ⟨z⟩ := closed_point (K := K) (B := T) (L := K)
  exact ⟨z.comp (IsScalarTower.toAlgHom K A T),
    ((IsLocalization.Away.algebraMap_isUnit a).map z).ne_zero⟩

/-- All equations holding at the given point may be retained simultaneously. -/
theorem specialize (φ : A →ₐ[K] L) {a : A} (ha : φ a ≠ 0) :
    ∃ ψ : A →ₐ[K] K, ψ a ≠ 0 ∧ ∀ b, φ b = 0 → ψ b = 0 := by
  let I := RingHom.ker φ.toRingHom
  let e := Ideal.Quotient.liftₐ I φ (fun _ h ↦ h)
  obtain ⟨z,hz⟩ := specialize_ne e (a := Ideal.Quotient.mk I a) ha
  refine ⟨z.comp (Ideal.Quotient.mkₐ K I),hz,fun b hb ↦ ?_⟩
  change z (Ideal.Quotient.mk I b) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show b ∈ I from hb),map_zero]

/-- Equality of functions on all closed points satisfying an arbitrary list of
equations extends to field-valued points. -/
theorem transfer_equations (φ : A →ₐ[K] L) (Z : Set A) (hz : ∀ z ∈ Z, φ z = 0)
    (a b : A) (h : ∀ ψ : A →ₐ[K] K, (∀ z ∈ Z, ψ z = 0) → ψ a = ψ b) : φ a = φ b := by
  by_contra he
  obtain ⟨ψ,hψ,ht⟩ := specialize φ (a := a-b) (by rw [map_sub];exact sub_ne_zero.mpr he)
  exact hψ (by rw [map_sub,h ψ (fun z h ↦ ht z (hz z h)),sub_self])

end BMSZ.Homogeneous
