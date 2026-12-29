import CombUnipotent.Orbit.Eigenflag.ExpansionPowers
import CombUnipotent.Orbit.Eigenflag.CompleteTarget

/-! # Completions of rings with a pointed polynomial presentation -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
  {I : Ideal A} {J : Ideal B} {f : B →+* D}

/-- Transfer every comparison modulo ideal powers across a
change of the source algebra. -/
theorem agrees_mod_powers.pre_equiv (h : agrees_mod_powers J f)
    (e : A ≃+* B) (he : I.map e.toRingHom = J) :
    agrees_mod_powers I (f.comp e.toRingHom) := by
  constructor
  · intro n a ha
    rw [← Ideal.map_map,he] at ha
    have hb := h.1 n (e a) ha
    rw [← he, ← Ideal.map_pow,Ideal.mem_map_iff_of_surjective _ e.surjective] at hb
    obtain ⟨x,hx,hx'⟩ := hb
    exact e.injective hx' ▸ hx
  · intro n y
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b,hb⟩ := h.2 n (Ideal.Quotient.mk _ d)
    obtain ⟨a,rfl⟩ := e.surjective b
    refine ⟨a,Ideal.Quotient.eq.mpr ?_⟩
    rw [← Ideal.map_map,he]
    exact Ideal.Quotient.eq.mp hb

/-- Complete a polynomial presentation preserving the point
ideal, with the expansion specified on all ordinary elements. -/
theorem complete_polynomial_model {K σ : Type*} [Field K] [Algebra K A] [Finite σ]
    (e : A ≃ₐ[K] MvPolynomial σ K)
    (he : I.map e.toRingEquiv.toRingHom = MvPolynomial.idealOfVars σ K) :
    ∃ u : AdicCompletion I A ≃ₐ[K] MvPowerSeries σ K,
      ∀ a, u (of I A a) = expand_at_zero σ K (e a) := by
  let v := (expand_at_zero σ K).comp e.toAlgHom
  have hv : agrees_mod_powers I v.toRingHom :=
    expansion_powers.pre_equiv e.toRingEquiv he
  have : IsAdicComplete (I.map v.toRingHom) (MvPowerSeries σ K) := by
    change IsAdicComplete (I.map ((expand_at_zero σ K).toRingHom.comp
      e.toRingEquiv.toRingHom)) _
    rw [← Ideal.map_map,he,expansion_ideal]
    infer_instance
  exact algebra_completion (u := v) hv

end BMSZ.Orbit.Eigenflag
