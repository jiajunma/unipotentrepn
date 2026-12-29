import CombUnipotent.Orbit.Eigenflag.OppositeResidualRank

/-! # Preservation of the scalar under matrix negation -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

omit [FiniteDimensional ℂ V] in
theorem map_neg_power (P : Submodule ℂ V) (T : Module.End ℂ V) (i : ℕ) :
    P.map ((-T)^i) = P.map (T^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]
  | succ i ih =>
    rw [pow_succ',pow_succ' T]
    change P.map ((-T) ∘ₗ ((-T)^i)) = P.map (T ∘ₗ (T^i))
    rw [Submodule.map_comp,Submodule.map_comp,ih]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨-y,Submodule.neg_mem _ hy,map_neg _ _⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨-y,Submodule.neg_mem _ hy,by simp⟩

omit [FiniteDimensional ℂ V] in
theorem residual_neg (C : ClassicalSpace V) (T : Module.End ℂ V)
    (P : Submodule ℂ V) (i : ℕ) :
    residualRank C (-T) P i = residualRank C T P i := by
  rw [residualRank,residualRank,map_neg_power]

/-- Negating the matrix preserves the scalar by changing to
the opposite eigenplane when the scalar is nonzero. -/
theorem incidence.negate (h : incidence C xs k T s P) :
    ∃ Q, incidence C xs k (-T) s Q := by
  by_cases hs : s = 0
  · subst s
    refine ⟨P,C.g.neg_mem h.1,h.2.1,h.2.2.1,fun x hx ↦ ?_,fun i ↦ ?_⟩
    · rw [LinearMap.neg_apply,h.2.2.2.1 x hx,zero_smul,neg_zero]
    · rw [residual_neg]
      exact h.2.2.2.2 i
  · refine ⟨ker (T + s • 1),C.g.neg_mem h.1,negative_null h.1 hs,
      h.negative_dimension hs,fun x hx ↦ ?_,fun i ↦ ?_⟩
    · rw [LinearMap.neg_apply,(negative_eigen T s x).mp hx,neg_smul,neg_neg]
    · rw [residual_neg,h.negative_residual_rank hs]
      exact h.2.2.2.2 i

end BMSZ.Orbit.Eigenflag
