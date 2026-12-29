import CombUnipotent.AC.OrbitOnSet
import CombUnipotent.AC.OrbitCoordinateLocus

/-! # Coordinate support under products and removal of a point
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}

/-- Support on field-valued points using coordinate denominators. -/
def points (X : ModuleCat.{0} R) : Set (B →ₐ[k] k) :=
  {x | ¬vanishes (denominators ι x) X}

theorem mem_points (hf : finiteOver ι X) (x : B →ₐ[k] k) :
    x ∈ points ι X ↔ coordinateIdeal ι X ≤ RingHom.ker x.toRingHom := by
  simp only [points, Set.mem_setOf_eq, vanishes_iff ι x hf, not_not]

theorem onSet_iff :
    onSet ι Z X ↔ finiteOver ι X ∧ points ι X ⊆ Z := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ Classical.byContradiction fun hn ↦ hx (h.2 x hn)⟩, ?_⟩
  exact fun h ↦ ⟨h.1, fun x hn ↦ Classical.byContradiction fun hx ↦ hn (h.2 hx)⟩

variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hu in
theorem points_stable (hf : finiteOver ι X) (x : B →ₐ[k] k) (hx : x ∈ points ι X) (g : Γ) :
    x.comp (ρ g) ∈ points ι X := by
  rw [mem_points ι hf] at hx ⊢
  exact fun _ ha ↦ hx (conjugate_mem ι ρ u hu X g ha)

end BMSZ.AC.Orbit
