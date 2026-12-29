import CombUnipotent.Orbit.Eigenflag.StableSign

/-! # The normalized involution interchanges the two null directions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

/-- The one-dimensional primitive space of either sign is
anisotropic when the level pairing is symmetric and preserved by S. -/
theorem sign_not_null (ht : T ∈ C.p) (h : PairSpace C T j P)
    (he : C.ε * (-1)^j = 1) (hd : C.d * (-1)^j = 1) {a : ℂ} (ha : a*a = 1)
    (hw : 0 < finrank ℂ (C.kernelEndPiece T j a)) : ¬ C.kernelEnd T j a ≤ P := by
  intro hp
  have eq (b : ℂ) (hb : b * (-1)^j = 1) : b = (-1)^j := by
    exact mul_right_cancel₀ (show (-1:ℂ)^j ≠ 0 by simp) (hb.trans (neg_one_square j).symm)
  obtain ⟨v,hv,hs,hn⟩ := primitive_witness (eq _ hd) (eq _ he) ht ha hw
  have hl : (T^j) v ∈ level T j := mem_prelevel.mpr (mem_ker.mpr hv)
  have hg : (T^j) v ∈ C.kernelEnd T j a := by
    refine graded_end.mpr ⟨hl,?_⟩
    rw [grade_pow ht,hs,map_smul,smul_smul,← mul_assoc,neg_one_square,one_mul]
  apply hn
  exact reflexive C _ _ (gap_iso ht.1 h (hp hg) (hp hg))

/-- In a split symmetric two-dimensional gap, neither null
direction is fixed by the Cartan action. -/
theorem moved_of_split (ht : T ∈ C.p) (h : PairSpace C T j P)
    (hP : finrank ℂ P = column T (j+1) + 1)
    (he : C.ε * (-1)^j = 1) (hd : C.d * (-1)^j = 1)
    (hs : split_sign C T j) : P.map C.L ≠ P := by
  intro hf
  obtain ⟨a,ha,u,hu,hp,hn⟩ := stable_sign ht h hP hf
  have hw : finrank ℂ (C.kernelEndPiece T j a) = 1 := by
    rw [split_sign,Prod.mk.injEq] at hs
    rcases ha with rfl|rfl
    · exact hs.1
    · exact hs.2
  exact sign_not_null ht h he hd (by rcases ha with rfl|rfl <;> norm_num)
    (show 0 < finrank ℂ (C.kernelEndPiece T j a) by omega) (sign_in_plane h hw hu hp hn)

end BMSZ.Orbit.Eigenflag
