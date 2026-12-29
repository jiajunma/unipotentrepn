import CombUnipotent.Orbit.Eigenflag.CartanLevels

/-! # Reading the exceptional column from the two kernel pieces -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

omit [FiniteDimensional ℂ V] in
theorem graded_end {x : V} {a : ℂ} :
    x ∈ C.kernelEnd T j a ↔ x ∈ level T j ∧ C.S x = a • x := by
  rw [C.mem_kernelEnd]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h ↦ ⟨h.1.1,h.2,h.1.2⟩⟩

omit [FiniteDimensional ℂ V] in
theorem end_project (ht : T ∈ C.p) {a : ℂ} (ha : a*a = 1) {x : V} (hx : x ∈ level T j) :
    x + a • C.S x ∈ C.kernelEnd T j a :=
  graded_end.mpr ⟨(level T j).add_mem hx ((level T j).smul_mem _ (graded_level ht hx)),
    grade_project C ha x⟩

theorem graded_column (ht : T ∈ C.p) (j : ℕ) :
    finrank ℂ (C.kernelEnd T j 1) + finrank ℂ (C.kernelEnd T j (-1)) = column T j := by
  have dis : Disjoint (C.kernelEnd T j 1) (C.kernelEnd T j (-1)) := by
    refine Submodule.disjoint_def.mpr fun x hp hm ↦ ?_
    have he := (graded_end.mp hp).2.symm.trans (graded_end.mp hm).2
    rw [one_smul,neg_one_smul] at he
    have eq : (2:ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
  have he : C.kernelEnd T j 1 ⊔ C.kernelEnd T j (-1) = level T j := by
    refine le_antisymm (sup_le (fun _ h ↦ (graded_end.mp h).1)
      (fun _ h ↦ (graded_end.mp h).1)) ?_
    intro x hx
    rw [← (C.kernelEnd T j 1 ⊔ C.kernelEnd T j (-1) : Submodule ℂ V).smul_mem_iff
      (show (2:ℂ) ≠ 0 by norm_num),two_smul]
    have hp := end_project ht (a := 1) (by norm_num) hx
    have hm := end_project ht (a := -1) (by norm_num) hx
    rw [one_smul] at hp
    rw [neg_one_smul] at hm
    exact Submodule.mem_sup.mpr ⟨_,hp,_,hm,by abel⟩
  rw [← Hermitian.dim_sup dis,he]
  rfl

theorem gap_grades (ht : T ∈ C.p) (hd : column T j = column T (j+1) + 2) :
    finrank ℂ (C.kernelEndPiece T j 1) + finrank ℂ (C.kernelEndPiece T j (-1)) = 2 := by
  have h := C.kernelEndPiece_add_finrank T j 1
  have h' := C.kernelEndPiece_add_finrank T j (-1)
  rw [← graded_column ht,← graded_column ht] at hd
  omega

end BMSZ.Orbit.Eigenflag
