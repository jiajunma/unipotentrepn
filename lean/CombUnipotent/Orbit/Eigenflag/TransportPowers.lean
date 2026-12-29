import CombUnipotent.Orbit.Eigenflag.PowerComparison

/-! # Comparing powers under an equivalent presentation -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- Recognize the finite comparisons after changing the model
of the target algebra, preserving the original elements. -/
theorem agrees_mod_powers.transport {D : Type*} [CommRing D]
    {g : A →+* D} (e : B ≃+* D) (he : ∀ a, e (f a) = g a)
    (h : agrees_mod_powers I g) : agrees_mod_powers I f := by
  have eq (n : ℕ) (b : B) : b ∈ I.map f ^ n ↔ e b ∈ I.map g ^ n := by
    have hg : e.toRingHom.comp f = g := RingHom.ext he
    rw [← hg,← Ideal.map_map,← Ideal.map_pow e.toRingHom,
      Ideal.mem_map_iff_of_surjective _ e.surjective]
    exact ⟨fun h ↦ ⟨b,h,rfl⟩,fun ⟨_,hx,hx'⟩ ↦ e.injective hx' ▸ hx⟩
  constructor
  · intro n a ha
    exact h.1 n a (he a ▸ (eq n _).mp ha)
  · intro n y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,ha⟩ := h.2 n (Ideal.Quotient.mk _ (e b))
    refine ⟨a,Ideal.Quotient.eq.mpr ((eq n _).mpr ?_)⟩
    rw [map_sub,he]
    exact Ideal.Quotient.eq.mp ha

end BMSZ.Orbit.Eigenflag
