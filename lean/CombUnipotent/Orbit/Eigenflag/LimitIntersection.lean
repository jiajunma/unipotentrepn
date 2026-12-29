import CombUnipotent.Orbit.Eigenflag.LimitNull

/-! # The two planes meet only in the next level -/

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

/-- If the first coefficient belongs to P, then in the second gap
the image of the second coefficient lies in the radical. -/
theorem negative_deep (ht : T ∈ C.g) (hs : C.ε * (-1)^1 = 1)
    (h : PairSpace C T 1 P) (hh : parameter_direction C P H) (hp : T y ∈ P)
    {w : V} (hw : T w = H y + y) : T y ∈ level T 2 := by
  have hy : (T^1) y ∈ P := by rwa [pow_one]
  rw [← pow_one T]
  refine (gap_radical ht (h.upper hy)).mp ?_
  intro v hv
  rw [gap_symm ht hs]
  change C.B ((T^1) v) y = 0
  rw [negative_pairing ht hh hv.1 hw]
  obtain ⟨b,_,e⟩ := h.lift (direction_on_kernel ht h.upper hh hv.1)
  rw [← e]
  exact gap_iso ht h (e.symm ▸ direction_on_kernel ht h.upper hh hv.1) hy

/-- The negative plane and the positive flag have no common
direction modulo the radical of the exceptional gap. -/
theorem negative_intersection (ht : T ∈ C.g) (hj : j ≤ 1) (hs : C.ε * (-1)^j = 1)
    (h : PairSpace C T j P) (hh : parameter_direction C P H) :
    negative_limit T H ⊓ P ≤ level T (j+1) := by
  intro z hz
  obtain ⟨y,w,hy,hw⟩ := negative_chain hz.1
  rw [hh.2.1 z hz.2,← two_smul ℂ] at hy
  refine ((level T (j+1)).smul_mem_iff (two_ne_zero : (2:ℂ) ≠ 0)).mp ?_
  rw [← hy]
  have hp := P.smul_mem (2:ℂ) hz.2
  rw [← hy] at hp
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl|rfl
  · exact ⟨(h.upper hp).1,⟨y,by rw [pow_one]⟩⟩
  · exact negative_deep ht hs h hh hp hw

end BMSZ.Orbit.Eigenflag
