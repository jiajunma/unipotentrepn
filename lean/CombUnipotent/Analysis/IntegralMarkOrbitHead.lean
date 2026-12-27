import CombUnipotent.Analysis.IntegralMarkStarResult

/-! # Graded heads for the nilpotent Jordan graph -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


omit [FiniteDimensional ℂ V]

theorem lower_stable (hx : x ∈ C.p) (n : ℕ) :
    ∀ v ∈ lower x n, C.S v ∈ lower x n := by
  rw [lower_eq]
  rintro v ⟨hv,h⟩
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp h
  refine ⟨mem_ker.mpr (grade_lower hx (mem_ker.mp hv)),?_⟩
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨_,mem_ker.mpr (grade_lower hx (mem_ker.mp hu)),_,?_,rfl⟩
  obtain ⟨z,rfl⟩ := hw
  exact ⟨-C.S z,by rw [map_neg,hx.2]⟩

theorem exists_grade_projection (hu : ∀ v ∈ U, C.S v ∈ U) :
    ∃ q : Module.End ℂ V, (∀ v ∈ U, q v = v) ∧ (∀ v, q v ∈ U) ∧
      ∀ v, q (C.S v) = C.S (q v) := by
  obtain ⟨A,hA⟩ := U.exists_isCompl
  let p := U.projection A hA
  have hp (v : V) (hv : v ∈ U) : p v = v := Submodule.projection_apply_left hA ⟨v,hv⟩
  have hr (v : V) : p v ∈ U := (U.projectionOnto A hA v).prop
  refine ⟨(2⁻¹:ℂ) • (p + C.S ∘ₗ p ∘ₗ C.S),?_,?_,?_⟩
  · intro v hv
    change (2⁻¹:ℂ) • (p v + C.S (p (C.S v))) = v
    rw [hp _ hv,hp _ (hu _ hv),C.S_sq,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  · exact fun v ↦ U.smul_mem _ (U.add_mem (hr v) (hu _ (hr (C.S v))))
  intro v
  change (2⁻¹:ℂ) • (p (C.S v) + C.S (p (C.S (C.S v)))) =
    C.S ((2⁻¹:ℂ) • (p v + C.S (p (C.S v))))
  rw [map_smul,map_add,C.S_sq,C.S_sq,add_comm]

structure GradedHead (C : ClassicalSpace V) (x : Module.End ℂ V) (n : ℕ)
    (U : Submodule ℂ V) : Prop extends Head x n U where
  stable : ∀ v ∈ U, C.S v ∈ U

theorem graded_head (hx : x ∈ C.p) (n : ℕ) : ∃ U, GradedHead C x n U := by
  obtain ⟨p,hp,hr,hc⟩ := exists_grade_projection (lower_stable hx n)
  refine ⟨ker p ⊓ ker (x^(n+1)),⟨⟨?_,?_⟩,?_⟩⟩
  · exact Submodule.disjoint_def.mpr fun v hv hw ↦ (hp v hv).symm.trans (mem_ker.mp hw.1)
  · refine le_antisymm (sup_le (lower_le _ _) inf_le_right) ?_
    intro v hv
    refine Submodule.mem_sup.mpr ⟨_,hr v,v - p v,⟨mem_ker.mpr ?_,
      Submodule.sub_mem _ hv (lower_le x n (hr v))⟩,add_sub_cancel _ _⟩
    rw [map_sub,hp _ (hr v),sub_self]
  intro v hv
  exact ⟨mem_ker.mpr (by rw [hc,mem_ker.mp hv.1,map_zero]),
    mem_ker.mpr (grade_lower hx (mem_ker.mp hv.2))⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded
