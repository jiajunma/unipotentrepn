import CombUnipotent.Analytic.Spanning

/-! # Weights of the raising centralizer -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}

theorem centralizer_weights [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : IsSl2Triple h e f)  :
    ∃ n : ℕ, LinearMap.ker (toEnd ℂ L L e) = pieces h e ⊤ n := by
  obtain ⟨n, hn⟩ : IsNilpotent (toEnd ℂ L L f) := (adjointAction t).flip.nil
  refine ⟨n, le_antisymm ?_ ?_⟩
  · intro x hx
    refine highest_decomposition t ⊤ (fun _ _ => by simp) n
      (by simp) (LinearMap.mem_ker.mp hx) ?_
    rw [hn]
    rfl
  · intro x hx
    exact LinearMap.mem_ker.mpr (pieces_support hx).2

/-- In the raising image, highest vectors have strictly positive weights. -/
theorem highest_positive [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : IsSl2Triple h e f) {x : L}
    (hx : x ∈ LinearMap.range (toEnd ℂ L L e)) (he : ⁅e, x⁆ = 0) :
    x ∈ Submodule.span ℂ (positive h) := by
  let K := LinearMap.range (toEnd ℂ L L e)
  have hs : ∀ v ∈ K, ⁅h, v⁆ ∈ K := fun _ hv => raising_range_stable t hv
  obtain ⟨n, hn⟩ : IsNilpotent (toEnd ℂ L L f) := (adjointAction t).flip.nil
  have hp := highest_decomposition t K hs n hx he (by rw [hn]; rfl)
  refine pieces_positive h e K n ?_ hp
  intro y hy hey hhy
  exact Submodule.disjoint_def.mp (image_kernel_disjoint t) y hy
    (LinearMap.mem_ker.mpr (primitive_zero_lowering t hey hhy))

theorem lowering_unique [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : IsSl2Triple h e f) {f' : L}
    (s : IsSl2Triple h e f') :
    f' = f := by
  apply sub_eq_zero.mp
  by_contra hv
  have he : ⁅e, f' - f⁆ = 0 := by
    rw [lie_sub, s.lie_e_f, t.lie_e_f, sub_self]
  apply nonnegative_primitive t.symm hv he 0
  rw [neg_lie, lie_sub, s.lie_lie_smul_f ℂ, t.lie_lie_smul_f ℂ,
    Nat.cast_zero, zero_add, smul_sub]
  abel

end BMSZ.Counting.Analytic
