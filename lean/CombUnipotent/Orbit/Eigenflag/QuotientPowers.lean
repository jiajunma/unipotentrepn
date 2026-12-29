import CombUnipotent.Orbit.Eigenflag.ReduceIdeal

/-! # Descent of the finite comparisons through an arbitrary ideal -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

theorem map_quotient_ideal {J : Ideal A} {g : A ⧸ J →+* B ⧸ J.map f}
    (hg : ∀ a, g (Ideal.Quotient.mk J a) = Ideal.Quotient.mk _ (f a)) :
    (I.map (Ideal.Quotient.mk J)).map g =
      (I.map f).map (Ideal.Quotient.mk (J.map f)) := by
  rw [Ideal.map_map,Ideal.map_map]
  exact congrArg (fun u : A →+* B ⧸ J.map f ↦ I.map u) (RingHom.ext hg)

/-- Identifications at every adic order descend through
an arbitrary ideal and its extension. -/
theorem agrees_mod_powers.quotient (h : agrees_mod_powers I f)
    {J : Ideal A} {g : A ⧸ J →+* B ⧸ J.map f}
    (hg : ∀ a, g (Ideal.Quotient.mk J a) = Ideal.Quotient.mk _ (f a)) :
    agrees_mod_powers (I.map (Ideal.Quotient.mk J)) g := by
  constructor
  · intro n x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hg,map_quotient_ideal hg,← Ideal.map_pow] at hx
    obtain ⟨b,hb,e⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hx
    exact h.recover_ideal J n hb (Ideal.Quotient.eq.mp e.symm)
  · intro n y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,ha⟩ := h.2 n (Ideal.Quotient.mk _ b)
    refine ⟨Ideal.Quotient.mk J a,?_⟩
    rw [RingHom.comp_apply,hg,Ideal.Quotient.eq,← map_sub,map_quotient_ideal hg,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp ha)

end BMSZ.Orbit.Eigenflag
