import CombUnipotent.AC.OrbitCoordinateLocus
import CombUnipotent.AC.OrbitComplement

/-! # An open length at a minimal prime of a separated orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

variable [IsNoetherianRing B] {D : ModuleCat.{0} R → Prop}
    (hd : subquotients D) (hfin : ∀ X, D X → finiteOver ι X)

include hu hd hfin in
theorem generic_length (Z : Set (B →ₐ[k] k)) (x : B →ₐ[k] k) (hx : x ∈ Z)
    (hbound : ∀ X, D X → equations Z ≤ (coordinateIdeal ι X).radical)
    (b : B) (hb : x b ≠ 0) (ho : ∀ y ∈ Z, y b ≠ 0 → ∃ g, y = x.comp (ρ g)) :
    ∃ P : PrimeSpectrum B, P.asIdeal ∈ (equations Z).minimalPrimes ∧
      P.asIdeal ≤ RingHom.ker x.toRingHom ∧
      openLength D (complement ι x D) (lengthAt ι P) := by
  have hi : equations Z ≤ RingHom.ker x.toRingHom := fun a ha ↦ (mem_equations Z a).mp ha x hx
  have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p,hp,hpx⟩ := Ideal.exists_minimalPrimes_le hi
  let P : PrimeSpectrum B := ⟨p,hp.isPrime⟩
  have fin (X) (h : D X) := minimal_length ι P _ hp (hfin X h) (hbound X h)
  refine ⟨P,hp,hpx,?_⟩
  intro X hX
  constructor
  · rw [zero_at_prime ι P (hfin X hX) (fin X hX), complement, and_iff_right hX,
      vanishes_iff ι x (hfin X hX)]
    exact not_congr (generic_support ι ρ u hu Z x b hb ho P hp.1.2 hpx X).symm
  · intro U
    obtain ⟨ha,hc⟩ := hd.2 X hX U
    exact length_add ι P X U (fin _ ha) (fin _ hc)

end BMSZ.AC.Orbit
