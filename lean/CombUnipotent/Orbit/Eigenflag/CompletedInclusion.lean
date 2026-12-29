import CombUnipotent.Orbit.Eigenflag.FiniteCompletion

/-! # Finite inclusions and inversion of the scalar parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {J : Ideal B}

theorem power_bound.transport {D : Type*} [CommRing D] {s : A}
    (h : power_bound f s n) (e : B ≃+* D) :
    power_bound (e.toRingHom.comp f) s n := by
  intro d
  obtain ⟨b,rfl⟩ := e.surjective d
  obtain ⟨a,ha⟩ := h b
  refine ⟨a,?_⟩
  change e (f a) = e (f s) ^ n * e b
  rw [ha,map_mul,map_pow]

theorem power_bound.bijective_away {s : A} (h : power_bound f s n)
    (hi : Function.Injective f) : Function.Bijective (Localization.awayMap f s) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a ha
    exact ⟨0,by rw [hi (ha.trans (_root_.map_zero f).symm),mul_zero]⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro b
    obtain ⟨a,ha⟩ := h b
    exact ⟨a,n,ha⟩

/-- A finite inclusion with surjective localization completes
to an inclusion with the same bounded-denominator property. -/
theorem completed_inclusion {k : Type*} [CommRing k] [Algebra k A] [Algebra k B]
    [IsNoetherianRing A] {p : A →ₐ[k] B} (I : Ideal A)
    (hf : p.toRingHom.Finite) (hi : Function.Injective p)
    {s : A} (hs : Function.Surjective (Localization.awayMap p.toRingHom s)) :
    ∃ u : AdicCompletion I A →ₐ[k] AdicCompletion (I.map p.toRingHom) B,
      realizes_residues I (I.map p.toRingHom) p.toRingHom u.toRingHom ∧
      Function.Injective u ∧ ∃ n, power_bound u.toRingHom (of I A s) n := by
  obtain ⟨u,hu,hu',he⟩ := finite_completion I hf hi
  have hk (r : k) : u (algebraMap k _ r) = algebraMap k _ r := by
    rw [AdicCompletion.algebraMap_apply,AdicCompletion.algebraMap_apply,hu.of]
    exact congrArg _ (p.commutes r)
  obtain ⟨n,hn⟩ := uniform_power_of_away hf s hs
  exact ⟨{ u with commutes' := hk },hu,hu',n,he _ _ hn⟩

end BMSZ.Orbit.Eigenflag
