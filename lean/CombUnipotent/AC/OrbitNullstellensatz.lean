import Mathlib.RingTheory.Nullstellensatz

/-! # Maximal ideals of a finite type algebra over an algebraically closed field
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

theorem point_of_maximal {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
  [Algebra.FiniteType k B] (I : Ideal B) (h : I.IsMaximal) :
  ∃ x : B →ₐ[k] k, RingHom.ker x.toRingHom = I := by
  have : I.IsMaximal := h
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite k (B ⧸ I) := by
    apply finite_of_finite_type_of_isJacobsonRing
  have φ : (B ⧸ I) →ₐ[k] k := by
    apply IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k I), ?_⟩
  ext a
  rw [RingHom.mem_ker]
  change φ (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
  constructor
  · intro ha
    have h0 : Ideal.Quotient.mk I a = 0 := φ.injective (by simpa using ha)
    rwa [Ideal.Quotient.eq_zero_iff_mem] at h0
  · intro ha
    have h0 : Ideal.Quotient.mk I a = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [h0, map_zero]

end BMSZ.AC.Orbit
