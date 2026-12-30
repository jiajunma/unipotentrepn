import CombUnipotent.Orbit.Eigenflag.FixedPrimeStable
import CombUnipotent.Orbit.Eigenflag.StableCount

/-! # The signed coefficient as a count of fixed completed components -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

open ClassicalSpace.PolarOrbit
open SYD BMSZ.Analysis

variable {s : Kind} {E : SYD}
  {e : image_completion T (cols E) k b ≃ₐ[ℂ] image_completion T (cols E) k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T (cols E) k b))}

/-- Count the actual fixed components in the ordinary and
the two exceptional situations using the signed diagram. -/
theorem fixed_prime_count {D : ILS} (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D)
    (ha : cartan_action T (cols E) k b e)
    (hπ : ∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom) :
    {r | π r = r}.ncard =
      if exceptional (orthogonal s) k (cols E) then
        (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0)
      else 1 := by
  rw [fixed_prime_stable hp.typed.partition hp.positive (permitted_second hp)
    hr.sign ht hc ha hπ]
  exact stable_count hr hp ht hc hf

/-- On a permitted term the signed coefficient is the source
coefficient times the number of fixed completed components. -/
theorem fixed_prime_cycle_count {D : ILS} {c p : Signs} {m : SYD.Cycle}
    (hr : RowType C s 0) (hp : Permitted s k E) (hc : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c)) (hm : Over s (cols E) p m)
    (ha : cartan_action T (cols E) k b e)
    (hπ : ∀ r, (π r).val = r.val.comap e.toRingEquiv.toRingHom) :
    inductionMap s k m (point D.unmark) = m (point E) * ({r | π r = r}.ncard : ℤ) := by
  have ht' := Infinitesimal.diagram_columns ht hn hf
  have hs : HasShape (term s k E c) (induceComplex s k (cols E)) := by
    rw [← (hp.term_spec hc).2.2]
    exact fun _ ↦ rfl
  have h := ht'.change (Augmentation.same_shape he hs)
  rw [fixed_prime_stable hp.typed.partition hp.positive (permitted_second hp)
    hr.sign ht h ha hπ]
  exact stable_cycle_count hr hp hc ht hn hf he hm

end BMSZ.Orbit.Eigenflag
