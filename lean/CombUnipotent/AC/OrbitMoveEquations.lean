import CombUnipotent.AC.OrbitCoordinateLocus

/-! # Transport equations from one point to its orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

theorem move_equations {Γ : Type} (ρ : Γ → B →ₐ[k] B)
  {U V : Set (B →ₐ[k] k)} (hv : ∀ y ∈ V, ∀ g, y.comp (ρ g) ∈ V)
  (x : B →ₐ[k] k) (hu : ∀ z ∈ U, ∃ g, z = x.comp (ρ g))
  (hx : equations V ≤ RingHom.ker x.toRingHom) :
  equations V ≤ equations U := by
  intro a ha
  rw [mem_equations] at ha ⊢
  intro z hz
  obtain ⟨g, rfl⟩ := hu z hz
  rw [AlgHom.comp_apply]
  have h : ρ g a ∈ equations V := by
    rw [mem_equations]
    intro y hy
    exact ha (y.comp (ρ g)) (hv y hy g)
  exact hx h

end BMSZ.AC.Orbit
