import CombUnipotent.Orbit.Eigenflag.FrameOperator

/-! # Recovering all Plücker coordinates from a single nonzero bracket -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

omit [FiniteDimensional ℂ V] in
theorem frame_change {w : Fin k → V}
    (ht : ∀ i j, L i (w j) = if i = j then 1 else 0)
    (hv : ∀ i, v i ∈ Submodule.span ℂ (Set.range w))
    (M : Fin k → Dual ℂ V) : plucker v M = plucker w M * plucker v L := by
  rw [plucker_det,plucker_det,plucker_det,← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.mul_apply]
  have he := congrArg (M i) (frame_operator_fixed ht (hv j))
  rw [frame_operator_apply,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he.symm.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

omit [FiniteDimensional ℂ V] in
/-- The line of a plane with a normalized frame can be read
at one bracket. All remaining brackets are forced. -/
theorem plane_line.change (h : plane_line P p) {w : Fin k → V}
    (ht : ∀ i j, L i (w j) = if i = j then 1 else 0)
    (hw : Submodule.span ℂ (Set.range w) = P) : p = p L • plucker w := by
  obtain ⟨_,v,c,hv,rfl⟩ := h
  have hm (i : Fin k) : v i ∈ Submodule.span ℂ (Set.range w) := hw.symm ▸ hv i
  apply AlternatingMap.ext
  intro M
  change c * plucker v M = (c * plucker v L) * plucker w M
  rw [frame_change ht hm M,mul_comm (plucker w M),mul_assoc]

/-- The Plücker tensor is recovered with the original scale,
also for a nonnormalized choice of the initial representative. -/
theorem plucker_reconstruction (h : plane_line P p) (hp : p L ≠ 0) :
    p = p L • plucker (normalized_columns L p) :=
  h.change (normalized_test hp) (h.recover hp)

end BMSZ.Orbit.Eigenflag
