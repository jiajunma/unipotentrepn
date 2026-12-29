import CombUnipotent.Orbit.Eigenflag.TwoLines

/-! # Classification of the flags in a symmetric two-dimensional gap -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- All points over the gap, with witnesses for the two null
directions. Neither direction requires a choice of real structure. -/
theorem gap_planes (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1)
    (hd : column T j = column T (j+1) + 2) :
    ∃ (P Q : Submodule ℂ V) (x y : V), P ≠ Q ∧ (T^j) x ∈ P ∧ (T^j) y ∈ Q ∧
      gap_form C T j x y ≠ 0 ∧
      ∀ R, (PairSpace C T j R ∧ finrank ℂ R = column T (j+1) + 1) ↔ R = P ∨ R = Q := by
  obtain ⟨P,h,hP⟩ := pair_gap ht hd
  obtain ⟨x,hx,hn,hx₀,_⟩ := gap_generator ht h hP
  obtain ⟨y,hy,hxy,hy₀⟩ := null_partner ht hs (h.upper hx) hn hx₀
  have hn' : (T^j) y ∉ level T (j+1) := fun e ↦ hxy (gap_iso ht h hx (h.lower e))
  obtain ⟨Q,g,hQ,hy'⟩ := plane_of_null ht hy hn' hy₀
  have ne : P ≠ Q := fun e ↦ hxy (gap_iso ht g (e ▸ hx) hy')
  refine ⟨P,Q,x,y,ne,hx,hy',hxy,fun R ↦ ?_⟩
  constructor
  · rintro ⟨r,hR⟩
    obtain ⟨z,hz,_,hz₀,e⟩ := gap_generator ht r hR
    exact (null_alternatives ht hs h g (by omega) (by omega) hx hy' hxy
      (r.upper hz) hz₀).imp (plane_eq h hP hR e) (plane_eq g hQ hR e)
  · rintro (rfl|rfl)
    · exact ⟨h,hP⟩
    · exact ⟨g,hQ⟩

end BMSZ.Orbit.Eigenflag
