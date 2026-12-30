import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! # Minimal primes under an involution of a commutative ring -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A : Type*} [CommRing A] {f : A →+* A}

theorem comap_involutive (hf : Function.Involutive f) :
    Function.Involutive (Ideal.comap f) := by
  intro p
  ext x
  change f (f x) ∈ p ↔ x ∈ p
  rw [hf]

theorem comap_minimal (hf : Function.Involutive f) {p : Ideal A}
    (hp : p ∈ minimalPrimes A) : p.comap f ∈ minimalPrimes A := by
  have h := (IsMinimalPrime.iff_minimal p).mp hp
  have := h.1
  refine (IsMinimalPrime.iff_minimal _).mpr ⟨Ideal.comap_isPrime _ _,?_⟩
  intro q hq hle
  have hq' : q.comap f ≤ p := by
    intro x hx
    have hx' : f (f x) ∈ p := hle hx
    rwa [hf] at hx'
  have hs : p ≤ q.comap f := h.2 (Ideal.comap_isPrime _ _) hq'
  intro x hx
  have hx' : f (f x) ∈ q := hs hx
  rwa [hf] at hx'

/-- The pullback permutation on all minimal primes. -/
theorem minimal_permutation (hf : Function.Involutive f) :
    ∃ e : Equiv.Perm (minimalPrimes A),
      Function.Involutive e ∧ ∀ p, (e p).val = p.val.comap f := by
  let u : minimalPrimes A → minimalPrimes A :=
    fun p ↦ ⟨p.val.comap f,comap_minimal hf p.prop⟩
  have hu : Function.Involutive u := fun _ ↦ Subtype.ext (comap_involutive hf _)
  exact ⟨⟨u,u,hu,hu⟩,hu,fun _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
