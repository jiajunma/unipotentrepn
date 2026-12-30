import CombUnipotent.Orbit.Eigenflag.NegativePencilLabel
import CombUnipotent.Orbit.Eigenflag.CartanIncidence

/-! # Cartan transport of parameter directions and opposite pairs -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T H : Module.End ℂ V} {P Q : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k : ℕ}

omit [FiniteDimensional ℂ V] in
/-- Transporting the plane by the Cartan isometry conjugates a
unit scalar direction by theta, without changing its speed. -/
theorem parameter_direction.cartan (h : parameter_direction C P H) :
    parameter_direction C (P.map C.L) (C.theta H) := by
  refine ⟨C.theta_mem_g h.1,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.theta_L,h.2.1 x hx]
  · intro z hz
    obtain ⟨e,he,_⟩ := cartan_isometry C
    obtain ⟨x,hx⟩ := e.surjective z
    change e.toLinearMap x = z at hx
    rw [he] at hx
    subst z
    rw [C.theta_L]
    refine ⟨H x,h.2.2 x ?_,rfl⟩
    intro u hu
    rw [← C.B_L u x]
    exact hz _ ⟨u,hu,rfl⟩

/-- The isometry of the central fibre preserves the opposite relation,
including the case of just one plane. -/
theorem opposite.cartan (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.p) (hc : HasColumns T (induce o k xs))
    (h : opposite C T xs k P Q) :
    opposite C T xs k (P.map C.L) (Q.map C.L) := by
  refine ⟨cartan_flag hp hk h₂ ht hc h.1,cartan_flag hp hk h₂ ht hc h.2.1,?_⟩
  intro R hr
  rcases h.2.2 _ (cartan_flag hp hk h₂ ht hc hr) with hR|hR
  · exact .inl ((cartan_square C R).symm.trans (congrArg (·.map C.L) hR))
  · exact .inr ((cartan_square C R).symm.trans (congrArg (·.map C.L) hR))

end BMSZ.Orbit.Eigenflag
