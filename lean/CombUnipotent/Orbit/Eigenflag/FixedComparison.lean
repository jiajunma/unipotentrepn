import CombUnipotent.Orbit.Eigenflag.DifferencePower
import CombUnipotent.Orbit.Eigenflag.PowerAwayBijective

/-! # Scalar torsion for the map of fixed schemes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
  {s : A} {n : ℕ} {e : A →+* A} {u : B →+* B} {f : A →+* B} {r : B →+* D}

/-- A power clearing denominators for an equivariant inclusion still
clears the cokernel on fixed schemes. Its square kills the kernel, which
need not vanish before localization. -/
theorem fixed_comparison (hi : Function.Injective f) (hf : power_bound f s n)
    (hs : e s = s) (he : ∀ a, f (e a) = u (f a))
    (hr : Function.Surjective r) (hk : difference_ideal u = RingHom.ker r) :
    ∃ g : A ⧸ difference_ideal e →+* D,
      (∀ a, g (Ideal.Quotient.mk _ a) = r (f a)) ∧
      power_bound g (Ideal.Quotient.mk _ s) n ∧
      ∀ x, g x = 0 → Ideal.Quotient.mk _ s ^ (n+n) * x = 0 := by
  have h : difference_ideal e ≤ RingHom.ker (r.comp f) := by
    intro a ha
    have hx : f a ∈ difference_ideal u := difference_comap he ha
    rw [hk] at hx
    exact hx
  let q := Ideal.Quotient.mk (difference_ideal e)
  let g := Ideal.Quotient.lift _ (r.comp f) h
  have hg (a) : g (q a) = r (f a) := rfl
  refine ⟨g,hg,?_,?_⟩
  · intro y
    obtain ⟨b,rfl⟩ := hr y
    obtain ⟨a,ha⟩ := hf b
    refine ⟨q a,?_⟩
    change g (q a) = g (q s) ^ n * r b
    rw [hg,hg,ha,map_mul,map_pow]
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hx
    have ha : f a ∈ difference_ideal u := by
      rw [hk]
      exact hx
    obtain ⟨z,hz,hfz⟩ := difference_power hf hs he ha 1
    have hza : s ^ (n+n) * a = z := by
      apply hi
      rw [map_mul,map_pow,hfz,one_mul]
    change q s ^ (n+n) * q a = 0
    rw [← map_pow,← map_mul,hza]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

end BMSZ.Orbit.Eigenflag
