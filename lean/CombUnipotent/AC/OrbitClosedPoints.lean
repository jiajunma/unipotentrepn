import CombUnipotent.AC.OrbitPieces
import CombUnipotent.AC.OrbitPointSet

/-! # Supports are closed and finite unions are closed
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
variable {T U : Set (B →ₐ[k] k)} {S : Finset (Set (B →ₐ[k] k))}

theorem cutOut_points (hf : finiteOver ι X) : cutOut (points ι X) := by
  intro x hx
  rw [mem_points ι hf]
  refine le_trans ?_ hx
  intro a ha
  rw [mem_equations]
  exact fun y hy ↦ (mem_points ι hf y).mp hy ha

theorem cutOut_union (ht : cutOut T) (hu : cutOut U) : cutOut (T ∪ U) := by
  intro x hx
  by_contra hn
  have h₁ : ¬ equations T ≤ RingHom.ker x.toRingHom :=
    fun h ↦ hn (Or.inl (ht _ h))
  have h₂ : ¬ equations U ≤ RingHom.ker x.toRingHom :=
    fun h ↦ hn (Or.inr (hu _ h))
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp
    (show ¬ (↑(equations T) : Set B) ⊆ RingHom.ker x.toRingHom from h₁)
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp
    (show ¬ (↑(equations U) : Set B) ⊆ RingHom.ker x.toRingHom from h₂)
  have h : a*b ∈ equations (T ∪ U) := by
    rw [mem_equations]
    rintro y (hy|hy)
    · rw [map_mul, (mem_equations T a).mp ha y hy, zero_mul]
    · rw [map_mul, (mem_equations U b).mp hb y hy, mul_zero]
  have hz : x (a*b) = 0 := hx h
  rw [map_mul] at hz
  exact mul_ne_zero (show x a ≠ 0 from ha') (show x b ≠ 0 from hb') hz

end BMSZ.AC.Orbit
