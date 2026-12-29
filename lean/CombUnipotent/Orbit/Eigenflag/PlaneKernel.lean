import CombUnipotent.Orbit.Eigenflag.NullPartner

/-! # Null directions cut out the intermediate planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- A null direction outside the next level gives an intermediate
plane of precisely the required dimension. -/
theorem plane_of_null (ht : T ∈ C.g) {x : V}
    (hx : (T^j) x ∈ level T j) (hn : (T^j) x ∉ level T (j+1))
    (hq : gap_form C T j x x = 0) :
    ∃ P, PairSpace C T j P ∧ finrank ℂ P = column T (j+1) + 1 ∧ (T^j) x ∈ P := by
  refine ⟨_,pair_line ht (mem_prelevel.mp hx) hq,?_,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have hi : Disjoint (level T (j+1)) (ℂ ∙ ((T^j) x)) := by
    apply Submodule.disjoint_def.mpr
    intro u hu hu'
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu'
    by_cases ha : a = 0
    · rw [ha,zero_smul]
    exact (hn (((level T (j+1)).smul_mem_iff ha).mp hu)).elim
  have ne : (T^j) x ≠ 0 := by
    intro e
    exact hn (e.symm ▸ (level T (j+1)).zero_mem)
  rw [Hermitian.dim_sup hi,finrank_span_singleton ne]
  rfl

/-- A null plane is cut out in the level by pairing with its own
generator. Any complementary vector may be used for reduction. -/
theorem plane_kernel (ht : T ∈ C.g) (h : PairSpace C T j P)
    (hc : column T j = finrank ℂ P + 1)
    {x y z : V} (hx : (T^j) x ∈ P) (hy : (T^j) y ∈ level T j)
    (hne : gap_form C T j x y ≠ 0) (hz : (T^j) z ∈ level T j) :
    (T^j) z ∈ P ↔ gap_form C T j x z = 0 := by
  refine ⟨fun h' ↦ gap_iso ht h hx h',fun e ↦ ?_⟩
  have en : (T^j) y ∉ P := fun h' ↦ hne (gap_iso ht h hx h')
  obtain ⟨a,ha⟩ := reduce_line h.upper hc hy en hz
  have hp : (T^j) (z - a • y) ∈ P := by rw [map_sub,map_smul]; exact ha
  have he := gap_iso ht h hx hp
  rw [map_sub,map_smul,e,zero_sub,neg_eq_zero,smul_eq_mul] at he
  simpa only [(mul_eq_zero.mp he).resolve_right hne,zero_smul,sub_zero] using ha

end BMSZ.Orbit.Eigenflag
