import CombUnipotent.LeviExtension.RestrictionRegular

/-! # The compact vacuum and its conjugate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  (hc : CompactCoordinates s)

def compactVac : C(s.realCompact,ℂ) := ⟨_,hc.vacuum⟩

include hc in
theorem vacuum_norm [CompactSpace s.realCompact] (k : s.realCompact) :
    ‖s.vacuum k.val‖ = 1 := by
  obtain ⟨m,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hc.vacuum.norm.continuousOn)
  have hu (x : s.realCompact) : ‖s.vacuum x.val‖ ≤ 1 := by
    have he : ‖s.vacuum (m.val*x.val)‖ ≤ ‖s.vacuum m.val‖ := h (Set.mem_univ (m*x))
    rw [map_mul,norm_mul] at he
    exact le_of_mul_le_mul_left (he.trans_eq (mul_one _).symm)
      (norm_pos_iff.mpr (s.vacuum_ne _))
  refine le_antisymm (hu k) ?_
  have he := mul_le_mul_of_nonneg_left (hu k⁻¹) (norm_nonneg (s.vacuum k.val))
  rw [← norm_mul,← map_mul,Subgroup.coe_inv,mul_inv_cancel,map_one,norm_one,mul_one] at he
  exact he

theorem vacuum_star [CompactSpace s.realCompact] (k : s.realCompact) :
    star (compactVac hc k) = s.vacuum k.val⁻¹ := by
  apply mul_left_cancel₀ (s.vacuum_ne k.val)
  rw [← map_mul,mul_inv_cancel,map_one]
  exact (Complex.mul_conj' _).trans (by rw [vacuum_norm hc k]; simp)

theorem vacuum_left [IsTopologicalGroup s.realCompact] (k : s.realCompact) :
    left s.realCompact k (compactVac hc) = s.vacuum k.val⁻¹ • compactVac hc :=
  ContinuousMap.ext fun x ↦ map_mul s.vacuum k.val⁻¹ x.val

theorem vacuum_finite [IsTopologicalGroup s.realCompact] :
    FiniteDimensional ℂ (Howe.orbit (left s.realCompact) (compactVac hc)) := by
  apply finite_in _ (Submodule.fg_span_singleton (R := ℂ) (compactVac hc))
  intro k
  rw [vacuum_left]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end BMSZ.Theory.LeviExtension.CompactBase
