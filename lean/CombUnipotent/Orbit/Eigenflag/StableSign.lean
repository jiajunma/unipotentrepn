import CombUnipotent.Orbit.Eigenflag.MissingSign

/-! # Lifting a pure sign from a stable intermediate plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

/-- A stable intermediate plane contains a vector of pure sign
which survives in the quotient. -/
theorem stable_sign (ht : T ∈ C.p) (h : PairSpace C T j P)
    (hd : finrank ℂ P = column T (j+1) + 1) (hf : P.map C.L = P) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      ∃ u ∈ C.kernelEnd T j a, u ∈ P ∧ u ∉ level T (j+1) := by
  obtain ⟨x,hx,hn,_⟩ := gap_generator ht.1 h hd
  let u := (T^j) x
  have hs : C.S u ∈ P := by
    rw [cartan_image] at hf
    exact (le_of_eq hf) (show C.S u ∈ P.map C.S from ⟨u,hx,rfl⟩)
  have hp := end_project ht (a := 1) (by norm_num) (h.upper hx)
  have hm := end_project ht (a := -1) (by norm_num) (h.upper hx)
  rw [one_smul] at hp
  rw [neg_one_smul] at hm
  by_cases he : u + C.S u ∈ level T (j+1)
  · refine ⟨-1,.inr rfl,_,hm,P.add_mem hx (P.neg_mem hs),fun he' ↦ hn ?_⟩
    rw [← (level T (j+1)).smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)]
    convert (level T (j+1)).add_mem he he' using 1
    dsimp only [u]
    rw [two_smul]
    abel
  · exact ⟨1,.inl rfl,_,hp,P.add_mem hx hs,he⟩

/-- If a pure sign occurs with multiplicity one, its entire
bottom space would then be contained in the plane. -/
theorem sign_in_plane (h : PairSpace C T j P) {a : ℂ}
    (ha : finrank ℂ (C.kernelEndPiece T j a) = 1)
    {u : V} (hu : u ∈ C.kernelEnd T j a) (hp : u ∈ P)
    (hn : u ∉ level T (j+1)) : C.kernelEnd T j a ≤ P := by
  have hd := C.kernelEndPiece_add_finrank T j a
  rw [ha,add_comm] at hd
  intro v hv
  obtain ⟨c,hc⟩ := reduce_line (C.kernelEnd_succ_le T j a) hd.symm hu
    (fun he ↦ hn (graded_end.mp he).1) hv
  simpa only [sub_add_cancel] using P.add_mem (h.lower (graded_end.mp hc).1) (P.smul_mem c hp)

end BMSZ.Orbit.Eigenflag
