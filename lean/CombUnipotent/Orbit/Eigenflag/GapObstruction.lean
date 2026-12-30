import CombUnipotent.Orbit.Eigenflag.DistinctGapLifts
import CombUnipotent.Orbit.Eigenflag.ParameterPower
import CombUnipotent.Orbit.Eigenflag.OrbitPowerPairing

/-! # Gap pairings distinguish the normal directions of exceptional pencils -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

/-- Nonzero, opposite evaluations on a single normal
functional separate any two pencils from distinct planes. -/
theorem gap_obstruction (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hP : admissible C T xs k P) (hQ : admissible C T xs k Q) (n : Q ≠ P)
    (hh : parameter_direction C P H) (hf : parameter_direction C Q F) :
    H ∉ orbit_directions C T ∧ H - F ∉ orbit_directions C T := by
  obtain ⟨h₁,h₂',x,y,hx,hy,hxy⟩ := distinct_gap_lifts hp hk h₂ he ht hc hP hQ n
  obtain ⟨a,b⟩ := parameter_pairing ht h₁ h₂' hx hy hh hf
  have hx' : (T^(position xs k + 1)) x = 0 := by
    rw [pow_succ',mul_apply_eq_comp]
    exact mem_ker.mp (h₁.killed hx)
  have hy' : (T^(position xs k + 1)) y = 0 := by
    rw [pow_succ',mul_apply_eq_comp]
    exact mem_ker.mp (h₂'.killed hy)
  constructor
  · exact fun h ↦ hxy (a.symm.trans (orbit_power_pairing ht hx' hy' h))
  · intro h
    have e := orbit_difference_pairing ht hx' hy' h
    rw [a,b,← add_eq_zero_iff_eq_neg,← two_mul] at e
    exact hxy ((mul_eq_zero.mp e).resolve_left (by norm_num))

theorem sign_obstruction (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (ho : exceptional o k xs = true)
    (hP : admissible C T xs k P) (hh : parameter_direction C P H) :
    H - -H ∉ orbit_directions C T := by
  obtain ⟨Q,hQ,n⟩ := (second_plane_iff hp hk h₂ he ht hc hP).mpr ho
  obtain ⟨F,hf⟩ := parameter_exists hQ.1
  intro h
  rw [sub_neg_eq_add,← two_smul ℂ H] at h
  have h' := Submodule.smul_mem _ (2:ℂ)⁻¹ h
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at h'
  exact (gap_obstruction hp hk h₂ he ht hc hP hQ n hh hf).1 h'

end BMSZ.Orbit.Eigenflag
