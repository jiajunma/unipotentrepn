import CombUnipotent.Orbit.Eigenflag.ConeLine

/-! # The vanishing ideal of a geometric cone is homogeneous -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

/-- The ideal of a set of geometric cone points. -/
def cone_equations (S : Set ((R →ₐ[k] k) × (σ → k))) : Ideal (MvPolynomial σ R) :=
  ⨅ p : S, RingHom.ker (cone_eval p.val.1 p.val.2).toRingHom

theorem mem_cone_equations {p : MvPolynomial σ R} :
    p ∈ cone_equations S ↔ ∀ x z, (x,z) ∈ S → cone_eval x z p = 0 := by
  rw [cone_equations,Ideal.mem_iInf]
  exact ⟨fun h x z hz ↦ h ⟨(x,z),hz⟩,fun h y ↦ h y.val.1 y.val.2 y.prop⟩

theorem point_on_cone (hp : (x,z) ∈ S) :
    cone_equations S ≤ RingHom.ker (cone_eval x z).toRingHom :=
  fun _ h ↦ mem_cone_equations.mp h x z hp

/-- Closure under scaling of the projective variables suffices to
give homogeneity in those variables over the full base ring. -/
theorem cone_homogeneous [Infinite k]
    (hs : ∀ x z, (x,z) ∈ S → ∀ c : k, (x,c • z) ∈ S) :
    cone_ideal (cone_equations S) := by
  intro p hp d
  apply mem_cone_equations.mpr
  exact fun x z hx ↦ components_vanish (fun c ↦ mem_cone_equations.mp hp _ _ (hs x z hx c)) d

/-- Geometric closedness by polynomial equations on the base and cone. -/
def cone_closed (S : Set ((R →ₐ[k] k) × (σ → k))) : Prop :=
  ∀ x z, cone_equations S ≤ RingHom.ker (cone_eval x z).toRingHom → (x,z) ∈ S

end BMSZ.Orbit.Eigenflag
