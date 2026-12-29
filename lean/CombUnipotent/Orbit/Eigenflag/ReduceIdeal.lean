import CombUnipotent.Orbit.Eigenflag.PowerComparison

/-! # Reduction of an extended equation ideal modulo every power -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- Modulo a power, every element of the extended equation
ideal agrees with the image of an original equation. This
works without any finite generation hypothesis on J. -/
theorem agrees_mod_powers.reduce_ideal (h : agrees_mod_powers I f) (J : Ideal A)
    (n : ℕ) {b : B} (hb : b ∈ J.map f) :
    ∃ a ∈ J, b - f a ∈ I.map f ^ n := by
  let q := Ideal.Quotient.mk (I.map f ^ n)
  have hq : q b ∈ J.map (q.comp f) := by
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hb
  obtain ⟨a,ha,e⟩ := (Ideal.mem_map_iff_of_surjective (q.comp f) (h.2 n)).mp hq
  exact ⟨a,ha,Ideal.Quotient.eq.mp e.symm⟩

/-- Equality modulo the equation ideal and the nth power
can be reflected before completion. -/
theorem agrees_mod_powers.recover_ideal (h : agrees_mod_powers I f) (J : Ideal A)
    (n : ℕ) {a : A} {b : B} (hb : b ∈ I.map f ^ n) (he : f a - b ∈ J.map f) :
    Ideal.Quotient.mk J a ∈ (I.map (Ideal.Quotient.mk J)) ^ n := by
  obtain ⟨c,hc,e⟩ := h.reduce_ideal J n he
  have hm : a - c ∈ I ^ n := by
    apply h.1
    rw [map_sub,← sub_add_cancel (f a - f c) b,sub_right_comm]
    exact (I.map f ^ n).add_mem e hb
  have ha := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hm
  rwa [Ideal.map_pow,map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hc,sub_zero] at ha

end BMSZ.Orbit.Eigenflag
