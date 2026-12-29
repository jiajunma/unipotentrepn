import CombUnipotent.AC.OrbitCoordinateLocus

/-! # Closed sets of points and homogeneous pieces
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {Γ : Type} (ρ : Γ → B →ₐ[k] B)

/-- Closedness in the topology on the field-valued points. -/
def cutOut (T : Set (B →ₐ[k] k)) : Prop :=
  ∀ x, equations T ≤ RingHom.ker x.toRingHom → x ∈ T

/-- The transformations preserve this piece and take each of its
points to every other point of the piece. -/
def homogeneous (U : Set (B →ₐ[k] k)) : Prop :=
  (∀ x ∈ U, ∀ g, x.comp (ρ g) ∈ U) ∧
    ∀ x ∈ U, ∀ y ∈ U, ∃ g, y = x.comp (ρ g)

/-- The set obtained by adjoining a finite family to $T$. -/
def adjoinPieces (T : Set (B →ₐ[k] k)) (S : Finset (Set (B →ₐ[k] k))) :
    Set (B →ₐ[k] k) := {x | x ∈ T ∨ ∃ U ∈ S, x ∈ U}

theorem equations_anti {U V : Set (B →ₐ[k] k)} (h : U ⊆ V) : equations V ≤ equations U :=
  fun a ha ↦ (mem_equations U a).mpr fun y hy ↦ (mem_equations V a).mp ha y (h hy)

theorem eqs_at {U : Set (B →ₐ[k] k)} {x : B →ₐ[k] k} (hx : x ∈ U) :
    equations U ≤ RingHom.ker x.toRingHom := fun a ha ↦ (mem_equations U a).mp ha x hx

end BMSZ.AC.Orbit
