import CombUnipotent.Orbit.Eigenflag.CartanFrame

/-! # The permutation on special planes from the transformed pencil -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

variable {z y : V} {Q : Submodule ℂ V}

/-- The positive eigenspaces in the transformed pencil specialize
to the Cartan image of the opposite flag. -/
theorem cartan_limit (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) (hop : opposite C T xs k P Q) :
    PlaneLimit (fun s : ℂ ↦ Module.End.eigenspace (-C.theta (T + s • H)) s)
      (Q.map C.L) := by
  simp only [cartan_negative]
  exact cartan_frame C ((opposite_plane_iff hp hk h₂ he ht hc hP hh).mpr hop)

/-- A flag whose positive eigenspaces return to the same special
value after transforming the matrix by minus the Cartan involution. -/
def stable_limit (C : ClassicalSpace V) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (P : Submodule ℂ V) : Prop :=
  admissible C T xs k P ∧ ∃ H, parameter_direction C P H ∧
    PlaneLimit (fun s : ℂ ↦ Module.End.eigenspace (-C.theta (T + s • H)) s) P

theorem stable_limit_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    stable_limit C T xs k P ↔ fixed_choice C T xs k P := by
  constructor
  · rintro ⟨hP,H,hh,hf⟩
    obtain ⟨Q,hop⟩ := has_opposite hp hk h₂ he ht hc hP
    exact ⟨Q,hop,plane_limit_unique (cartan_limit hp hk h₂ he ht hc hP hh hop) hf⟩
  · rintro ⟨Q,hop,heq⟩
    obtain ⟨H,hh⟩ := parameter_exists hop.1.1
    refine ⟨hop.1,H,hh,?_⟩
    exact heq ▸ cartan_limit hp hk h₂ he ht hc hop.1 hh hop

end BMSZ.Orbit.Eigenflag
