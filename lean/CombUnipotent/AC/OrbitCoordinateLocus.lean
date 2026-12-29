import CombUnipotent.AC.OrbitPointSupport

/-! # Separating one orbit by a coordinate function
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

/-- Equations vanishing on a set of algebra-valued points. -/
def equations (Z : Set (B →ₐ[k] k)) : Ideal B :=
  ⨅ y ∈ Z, RingHom.ker y.toRingHom

theorem mem_equations (Z : Set (B →ₐ[k] k)) (a : B) :
    a ∈ equations Z ↔ ∀ y ∈ Z, y a = 0 := by
  simp only [equations, Ideal.mem_iInf, RingHom.mem_ker]
  rfl

variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hu in
theorem conjugate_mem (X : ModuleCat.{0} R) (g : Γ) {a : B} (ha : a ∈ coordinateIdeal ι X) :
    ρ g a ∈ coordinateIdeal ι X := by
  rw [coordinate_mem] at ha ⊢
  intro m
  rw [hu, mul_smul, mul_smul, ha, smul_zero]

include hu in
theorem generic_support (Z : Set (B →ₐ[k] k)) (x : B →ₐ[k] k)
    (b : B) (hb : x b ≠ 0) (ho : ∀ y ∈ Z, y b ≠ 0 → ∃ g, y = x.comp (ρ g))
    (P : PrimeSpectrum B) (hi : equations Z ≤ P.asIdeal)
    (hx : P.asIdeal ≤ RingHom.ker x.toRingHom) (X : ModuleCat.{0} R) :
    coordinateIdeal ι X ≤ P.asIdeal ↔ coordinateIdeal ι X ≤ RingHom.ker x.toRingHom := by
  refine ⟨fun h ↦ h.trans hx, ?_⟩
  intro h a ha
  have hprod : b * a ∈ equations Z := by
    rw [mem_equations]
    intro y hy
    rw [map_mul]
    by_cases hzero : y b = 0
    · rw [hzero, zero_mul]
    obtain ⟨g,rfl⟩ := ho y hy hzero
    have hz : x (ρ g a) = 0 := h (conjugate_mem ι ρ u hu X g ha)
    exact mul_eq_zero_of_right _ hz
  exact (P.isPrime.mem_or_mem (hi hprod)).resolve_left (fun h ↦ hb (hx h))

end BMSZ.AC.Orbit
