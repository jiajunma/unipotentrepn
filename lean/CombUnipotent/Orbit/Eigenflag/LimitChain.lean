import CombUnipotent.Orbit.Eigenflag.NegativeFrame
import CombUnipotent.Orbit.Eigenflag.Opposite

/-! # Two coefficient relations for the negative plane -/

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

/-- The first two nonconstant equations in a polynomial eigenvector.
We have changed the signs of alternate coefficients. -/
theorem negative_chain (hz : z ∈ negative_limit T H) :
    ∃ y w, T y = H z + z ∧ T w = H y + y := by
  have h := hz.2
  rw [eventual_eq] at h
  obtain ⟨y,hy,he⟩ := h
  rw [eventual_eq] at hy
  obtain ⟨w,_,hw⟩ := hy
  exact ⟨y,w,he,hw⟩

omit [FiniteDimensional ℂ V] in
theorem direction_on_kernel (ht : T ∈ C.g) (hl : P ≤ level T 1)
    (hh : parameter_direction C P H) (hz : z ∈ ker T) : H z ∈ P := by
  apply hh.2.2
  rw [BilinForm.mem_orthogonal_iff]
  intro u hu
  obtain ⟨v,rfl⟩ := (hl hu).2
  rw [pow_one]
  exact reflexive C _ _ (killed_perp ht le_rfl v z hz)

omit [FiniteDimensional ℂ V] in
theorem negative_pairing (ht : T ∈ C.g) (hh : parameter_direction C P H)
    (hz : z ∈ ker T) {w : V} (hw : T w = H y + y) :
    C.B z y = C.B (H z) y := by
  have h : C.B z (T w) = 0 := killed_perp ht le_rfl w z hz
  rw [hw,map_add] at h
  linear_combination h - hh.1 z y

theorem negative_first_level (ht : T ∈ C.g) (hl : P ≤ level T 1)
    (hh : parameter_direction C P H) : negative_limit T H ≤ level T 1 := by
  intro z hz
  obtain ⟨y,_,hy,_⟩ := negative_chain hz
  refine ⟨hz.1,?_⟩
  have ha := (hl (direction_on_kernel ht hl hh hz.1)).2
  rw [pow_one] at ha ⊢
  rw [← add_sub_cancel_left (H z) z,← hy]
  exact (range T).sub_mem ⟨y,rfl⟩ ha

end BMSZ.Orbit.Eigenflag
