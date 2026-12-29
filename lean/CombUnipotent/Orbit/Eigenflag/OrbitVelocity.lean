import CombUnipotent.Orbit.Eigenflag.SkewVelocity
import CombUnipotent.Classical.Trace

/-! # Orbit tangent spaces and the two Cartan eigensummands -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- Infinitesimal orbit directions are characterized by the
dual-number power rank equations at a classical nilpotent matrix. -/
theorem orbit_velocity_iff (ht : T ∈ C.g) (hn : IsNilpotent T) :
    A ∈ C.g ∧ rank_velocity T A ↔ ∃ D ∈ C.g, A = ⁅D,T⁆ := by
  constructor
  · rintro ⟨ha,hv⟩
    obtain ⟨D,h⟩ := gl_velocity hn hv
    exact skew_velocity ht ha h
  · rintro ⟨D,hd,rfl⟩
    exact ⟨C.lie_mem_g hd ht,commutator_velocity T D⟩

theorem velocity_components (ht : T ∈ C.g) (hn : IsNilpotent T) (ha : A ∈ C.g)
    (hv : rank_velocity T A) :
    ∃ K ∈ C.k, ∃ E ∈ C.p, A = ⁅K,T⁆ + ⁅E,T⁆ := by
  obtain ⟨D,hd,he⟩ := (orbit_velocity_iff ht hn).mp ⟨ha,hv⟩
  obtain ⟨K,hk,E,hp,rfl⟩ := Submodule.mem_sup.mp (C.cartan_sup.symm ▸ hd : D ∈ C.k ⊔ C.p)
  refine ⟨K,hk,E,hp,?_⟩
  rw [he,Ring.lie_def,Ring.lie_def,Ring.lie_def,add_mul,mul_add]
  abel

/-- The fixed directions in the classical orbit tangent are
exactly the compact Lie algebra directions in D2. -/
theorem cartan_velocity_iff (ht : T ∈ C.p) (hn : IsNilpotent T) :
    A ∈ C.p ∧ rank_velocity T A ↔ ∃ D ∈ C.k, A = ⁅D,T⁆ := by
  constructor
  · rintro ⟨ha,hv⟩
    obtain ⟨K,hk,E,hp,he⟩ := velocity_components ht.1 hn ha.1 hv
    have hz : ⁅E,T⁆ = 0 := by
      apply Submodule.disjoint_def.mp C.cartan_disjoint _ (C.lie_p_p hp ht)
      rw [show ⁅E,T⁆ = A - ⁅K,T⁆ by rw [he,add_sub_cancel_left]]
      exact C.p.sub_mem ha (C.lie_k_p hk ht)
    exact ⟨K,hk,by rwa [hz,add_zero] at he⟩
  · rintro ⟨D,hd,rfl⟩
    exact ⟨C.lie_k_p hd ht,commutator_velocity T D⟩

/-- The complementary directions in the compact summand
are supplied by the odd infinitesimal changes of frame. -/
theorem anti_velocity_iff (ht : T ∈ C.p) (hn : IsNilpotent T) :
    A ∈ C.k ∧ rank_velocity T A ↔ ∃ D ∈ C.p, A = ⁅D,T⁆ := by
  constructor
  · rintro ⟨ha,hv⟩
    obtain ⟨K,hk,E,hp,he⟩ := velocity_components ht.1 hn (C.mem_k.mp ha).1 hv
    have hz : ⁅K,T⁆ = 0 := by
      apply Submodule.disjoint_def.mp C.cartan_disjoint.symm _ (C.lie_k_p hk ht)
      rw [show ⁅K,T⁆ = A - ⁅E,T⁆ by rw [he,add_sub_cancel_right]]
      exact C.k.sub_mem ha (C.lie_p_p hp ht)
    exact ⟨E,hp,by rwa [hz,zero_add] at he⟩
  · rintro ⟨D,hd,rfl⟩
    exact ⟨C.lie_p_p hd ht,commutator_velocity T D⟩

end BMSZ.Orbit.Eigenflag
