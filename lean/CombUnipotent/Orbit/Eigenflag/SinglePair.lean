import CombUnipotent.Orbit.Eigenflag.Rank

/-! # The intrinsic classification at a single inserted pair -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The incidence with a prescribed middle is contained in the
incidence over the middle closure. -/
theorem of_flag (h : Flag C T xs [k] P) : admissible C T xs k P := by
  have hd := h.block.size
  have h₁ := h.outer 1
  simp only [ranks_cons,ranks_nil] at h₁
  have hz := Submodule.finrank_eq_zero.mp h₁
  refine ⟨h.null,by simpa using hd.symm,?_,fun i ↦ (h.residual i).le⟩
  intro x hx
  exact mem_ker.mpr (show T x ∈ (⊥ : Submodule ℂ V) from hz ▸
    (show T x ∈ P.map T from ⟨x,hx,rfl⟩))

/-- The two sharp ranks detect all flags, even if the inserted pair
lies deeper than the first three columns. -/
theorem single_pair_iff (hp : Partition o xs) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    admissible C T xs k P ↔ PairSpace C T (position xs k) P ∧ finrank ℂ P = k := by
  constructor
  · intro h
    exact ⟨⟨forced_bottom ht h ((hc _).trans (pair_right hp le_rfl)),h.2.2.1,
      forced_lift ht h ((hc _).trans (pair_left hp le_rfl))⟩,h.2.1⟩
  · rintro ⟨h,hd⟩
    exact of_flag (h.flag ht hp hc rfl hd)

/-- No flag over a top matrix has a boundary middle orbit. -/
theorem single_pair_exact (hp : Partition o xs) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    admissible C T xs k P ↔ Flag C T xs [k] P := by
  refine ⟨fun h ↦ ?_,of_flag⟩
  obtain ⟨hP,hd⟩ := (single_pair_iff hp ht hc).mp h
  exact hP.flag ht hp hc rfl hd

end BMSZ.Orbit.Eigenflag
