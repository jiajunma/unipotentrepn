import CombUnipotent.Orbit.Eigenflag.LimitIntersection

/-! # The negative plane inside an exceptional fibre -/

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

omit [FiniteDimensional ℂ V] in
theorem opposite_unique {R : Submodule ℂ V}
    (h : opposite C T xs k P Q) (g : opposite C T xs k P R) : Q = R := by
  have h₁ := h.2.2 R g.2.1
  have h₂ := g.2.2 Q h.2.1
  grind

theorem has_opposite (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P) :
    ∃ Q, opposite C T xs k P Q := by
  obtain ⟨U,W,_,hc'⟩ := top_flags hp hk h₂ he ht hc
  rcases (hc' P).mp hP with rfl|rfl
  · exact ⟨W,hP,(hc' W).mpr (.inr rfl),fun R ↦ (hc' R).mp⟩
  · exact ⟨U,hP,(hc' U).mpr (.inl rfl),fun R h ↦ ((hc' R).mp h).symm⟩

/-- A vector in the negative plane either lies in the radical or
spans the other null direction modulo that radical. -/
theorem negative_in_gap (ht : T ∈ C.g) (hj : j ≤ 1) (hs : C.ε * (-1)^j = 1)
    (h : PairSpace C T j P) (g : PairSpace C T j Q)
    (hPQ : ∀ R, PairSpace C T j R → finrank ℂ R = column T (j+1) + 1 → R = P ∨ R = Q)
    (hh : parameter_direction C P H) : negative_limit T H ≤ Q := by
  intro z hz
  by_cases hm : z ∈ P
  · exact g.lower (negative_intersection ht hj hs h hh ⟨hz,hm⟩)
  obtain ⟨x,e,hx⟩ := negative_null_lift ht hj hs h hh hz
  have hv : (T^j) x ∈ level T j := ⟨by rw [e]; exact hz.1,⟨x,rfl⟩⟩
  have hn : (T^j) x ∉ level T (j+1) := fun a ↦ hm (e ▸ h.lower a)
  obtain ⟨R,hr,hd,hx'⟩ := plane_of_null ht hv hn hx
  rw [e] at hx'
  rcases hPQ R hr hd with rfl|rfl
  · exact (hm hx').elim
  · exact hx'

end BMSZ.Orbit.Eigenflag
