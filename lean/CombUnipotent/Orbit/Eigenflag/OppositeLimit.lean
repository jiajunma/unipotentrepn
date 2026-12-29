import CombUnipotent.Orbit.Eigenflag.GapChoice

/-! # Characterization of the opposite flag by specialization -/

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

/-- The negative pencil specializes to the opposite flag for
every skew direction inducing the prescribed scalar and zero middle. -/
theorem opposite_limit (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) : opposite C T xs k P (negative_limit T H) := by
  obtain ⟨Q,hop⟩ := has_opposite hp hk h₂ he ht hc hP
  have hQ := hop.2.1
  suffices negative_limit T H = Q by rwa [this]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · cases hg : exceptional o k xs with
    | false =>
      rw [(ordinary_flag hp hk h₂ ht hc hg).mp hQ]
      exact negative_first_level ht ((ordinary_flag hp hk h₂ ht hc hg).mp hP).le hh
    | true =>
      have hj : position xs k ≤ 1 := by rw [top_position hp.sorted hk h₂]; split <;> simp
      have hs := sign_at_gap hp.sorted hk h₂ hg
      rw [← he] at hs
      have h {R : Submodule ℂ V} := exceptional_flag (P := R) hp hk h₂ ht hc hg
      exact negative_in_gap ht hj hs (h.mp hP).1 (h.mp hQ).1
        (fun R r hd ↦ hop.2.2 R (h.mpr ⟨r,hd⟩)) hh
  · rw [limit_dimension ht hP.2.2.1 hh,hP.2.1,hQ.2.1]

/-- The opposite choice is characterized by polynomial
specialization of the negative eigenspace. -/
theorem opposite_plane_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) :
    PlaneLimit (fun s : ℂ ↦ Module.End.eigenspace (T + s • H) (-s)) Q ↔
      opposite C T xs k P Q := by
  have h := opposite_limit hp hk h₂ he ht hc hP hh
  have hf := negative_frame ht hc.nilpotent hP.2.2.1 hh
  constructor
  · intro hq
    rwa [plane_limit_unique hq hf]
  · intro hq
    rwa [opposite_unique hq h]

end BMSZ.Orbit.Eigenflag
