import CombUnipotent.Orbit.Eigenflag.GapVelocity

/-! # Ambient power rank equations on the central incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- In a frame fixing the plane, the middle minors and
annihilation imply every ambient rank equation at parameter zero. -/
theorem ambient_minors (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (ha : A ∈ C.g) (hz : P ≤ ker A) (hm : middle_minors C P T A) :
    rank_velocity T A := by
  obtain ⟨h,_⟩ := (single_pair_iff hp ht (top_columns hp hk h₂ hc)).mp hP
  intro i
  rw [powerRank,minor_equations_iff]
  intro u hu
  rcases lt_trichotomy i (position xs k+1) with hi|rfl|hi
  · exact early_velocity ht h hm (by omega) (hu.symm ▸ P.zero_mem)
  · exact middle_power hp hk h₂ he ht hc hP ha hz hm hu
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [add_comm] at hn
    subst i
    exact late_velocity ht ha h hz hm (by omega) hu

/-- A central variation in the fixed frame is a commutator
with an infinitesimal stabilizer of the flag. -/
theorem central_frame (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (ha : A ∈ C.g) (hz : P ≤ ker A) (hm : middle_minors C P T A) :
    ∃ D ∈ C.g, P.map D ≤ P ∧ A = ⁅D,T⁆ := by
  have hv := ambient_minors hp hk h₂ he ht hc hP ha hz hm
  obtain ⟨D,hd,rfl⟩ := (orbit_velocity_iff ht hc.nilpotent).mp ⟨ha,hv⟩
  refine ⟨D,hd,flag_rigidity hp hk h₂ he ht hc hP ⟨hd,?_,?_⟩,rfl⟩
  · intro u hu
    have heq := mem_ker.mp (hz hu)
    rwa [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      mem_ker.mp (hP.2.2.1 hu),map_zero,zero_sub,neg_eq_zero] at heq
  · intro z hz hu
    have e := middle_minors_iff.mp hm _ z hz hu
    rwa [Ring.lie_def,commutator_power,LinearMap.sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp] at e

end BMSZ.Orbit.Eigenflag
