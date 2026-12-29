import CombUnipotent.Orbit.Eigenflag.IncidentEigenspaces

/-! # Every residual power rank is unchanged at the opposite eigenplane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

/-- For an isotropic eigenplane with nonzero eigenvalue, both
end terms in the lost rank identity are the full plane. -/
theorem eigen_residual_rank (ht : T ∈ C.g) (hp : C.Null P)
    (he : ∀ x ∈ P, T x = s • x) (hs : s ≠ 0) (i : ℕ) :
    residualRank C T P i + finrank ℂ P + finrank ℂ P = powerRank T i := by
  have ha : P ≤ (C.B.orthogonal P).map (T^i) := by
    intro x hx
    have hh : (T^i) x = s^i • x := by
      induction i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,mul_apply_eq_comp,he x hx,map_smul,ih,smul_smul,pow_succ']
    exact (Submodule.smul_mem_iff _ (pow_ne_zero i hs)).mp
      ⟨x,BilinForm.mem_orthogonal_iff.mpr (fun y hy ↦ hp y hy x hx),hh⟩
  have hb : P ≤ range (T^i) := ha.trans (by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩)
  have hx := lost_rank ht P i
  rw [inf_eq_right.mpr ha,inf_eq_right.mpr hb] at hx
  exact hx

omit [FiniteDimensional ℂ V] in
theorem negative_eigen (T : Module.End ℂ V) (s : ℂ) (u : V) :
    u ∈ ker (T + s • 1) ↔ T u = (-s) • u := by
  rw [mem_ker,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,neg_smul,
    add_eq_zero_iff_eq_neg]

omit [FiniteDimensional ℂ V] in
theorem negative_null (ht : T ∈ C.g) (hs : s ≠ 0) : C.Null (ker (T + s • 1)) := by
  intro x hx y hy
  have h := ht x y
  rw [(negative_eigen T s x).mp hx,(negative_eigen T s y).mp hy,
    BilinForm.smul_left,BilinForm.smul_right,← two_mul,← mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hs))

theorem incidence.negative_residual_rank (h : incidence C xs k T s P) (hs : s ≠ 0)
    (i : ℕ) : residualRank C T (ker (T + s • 1)) i = residualRank C T P i := by
  have ha := eigen_residual_rank h.1 h.2.1 h.2.2.2.1 hs i
  have hb := eigen_residual_rank h.1 (negative_null h.1 hs)
    (fun u ↦ (negative_eigen T s u).mp) (neg_ne_zero.mpr hs) i
  rw [h.negative_dimension hs] at hb
  rw [h.2.2.1] at ha
  exact Nat.add_right_cancel (Nat.add_right_cancel (hb.trans ha.symm))

end BMSZ.Orbit.Eigenflag
