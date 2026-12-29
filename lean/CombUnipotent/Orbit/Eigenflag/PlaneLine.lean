import CombUnipotent.Orbit.Eigenflag.NormalizedColumns

/-! # Recovering the given plane and a nonzero representative of each plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

/-- The line over a plane, including its vertex. -/
def plane_line (P : Submodule ℂ V) (p : Brackets V k) : Prop :=
  finrank ℂ P = k ∧ ∃ (v : Fin k → V) (c : ℂ), (∀ i, v i ∈ P) ∧ p = c • plucker v

omit [FiniteDimensional ℂ V] in
theorem plane_line.smul (h : plane_line P p) (c : ℂ) : plane_line P (c • p) := by
  obtain ⟨he,v,d,hv,rfl⟩ := h
  exact ⟨he,v,c*d,hv,(mul_smul _ _ _).symm⟩

theorem plane_line_exists (he : finrank ℂ P = k) :
    ∃ p : Brackets V k, plane_line P p ∧ p ≠ 0 := by
  let b := Module.finBasisOfFinrankEq ℂ P he
  let w : Fin k → V := fun j ↦ b j
  have hw : LinearIndependent ℂ w := b.linearIndependent.map' _ P.ker_subtype
  obtain ⟨L,hL⟩ := plucker_unit hw
  refine ⟨plucker w,⟨he,w,1,fun i ↦ (b i).prop,(one_smul _ _).symm⟩,?_⟩
  intro h
  rw [h] at hL
  exact zero_ne_one hL

theorem plane_line.column (h : plane_line P p) (L : Fin k → Dual ℂ V) (j : Fin k) :
    bracket_column L j p ∈ P := by
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro b
  change (b.comp P.mkQ) (bracket_column L j p) = 0
  rw [bracket_column_eval]
  obtain ⟨_,v,c,hv,rfl⟩ := h
  change c * (Matrix.of fun l i ↦ (Function.update L j (b.comp P.mkQ)) l (v i)).det = 0
  refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_row_eq_zero j ?_)
  intro i
  have hq : P.mkQ (v i) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hv i
  rw [Matrix.of_apply,Function.update_self,comp_apply,hq,map_zero]

theorem plane_line.recover (h : plane_line P p) (hp : p L ≠ 0) :
    bracket_plane L p = P := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (h.1.trans (bracket_dimension hp).symm).le
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact P.smul_mem _ (h.column L i)

end BMSZ.Orbit.Eigenflag
