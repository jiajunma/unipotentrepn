import CombUnipotent.Analysis.IntegralFockHalfLog

/-! # A lifted real axis through the positive part of each element -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]

variable (hf : (X.cover.proj.ker : Set G).Finite)

omit [IsTopologicalGroup G] [T2Space G] in
include hf in
theorem finite_defining : Finite X.defining.data.rep.ker := by
  have he : (X.defining.data.rep.ker : Set G) = (X.cover.proj.ker : Set G) := by
    ext g
    change M.rep (X.cover.proj g) = 1 ↔ X.cover.proj g = 1
    exact map_eq_one_iff M.rep M.rep.injective
  exact Set.finite_coe_iff.mpr (he.symm ▸ hf)

omit [IsTopologicalGroup G] [T2Space G] in
theorem inverter_matrix : (X.defining.data.rep X.inverterLift).val.toLinearMap = C.L := by
  rw [show X.defining.data.rep X.inverterLift = _ from
    (X.defining_surj C.inverter).choose_spec]
  rfl

include hf in
theorem polar_axis (g : G) :
    ∃ (k : Kernel.compact X.defining.data.rep) (γ : ℝ → G), Nonempty (SectionTen.Moment.Fock.Schrodinger.Axis X.defining.data.rep γ) ∧
      g = k.val * γ 1 := by
  obtain ⟨k,b,hk,hg,_,hr,hd,_⟩ := C.polar_decomposition (X.defining.data.rep g)
  obtain ⟨D⟩ := hd 1
  let d := fun t ↦ M.rep.symm (D.power t)
  have hc : Continuous d := M.path _ fun x f ↦ by
    simp only [d,M.rep.apply_symm_apply]
    exact D.power_continuous x f
  obtain ⟨γ,h₀,ha,hc',he⟩ := X.cover.lift_line hf d hc (by simp [d,D.power_zero])
    (by intro s t; simp only [d,D.power_add,map_mul])
  have hγ (t) : X.defining.data.rep (γ t) = D.power t := by
    change M.rep (X.cover.proj (γ t)) = _
    simp only [he,d,M.rep.apply_symm_apply]
  have hm : g * (γ 1)⁻¹ ∈ Kernel.compact X.defining.data.rep := by
    change (X.defining.data.rep _).val ∈ C.compactGroup
    rw [map_mul,map_inv,hγ,D.power_one,hg]
    change (k * b 1 * (b 1)⁻¹).val ∈ C.compactGroup
    rw [mul_inv_cancel_right]
    exact hk
  refine ⟨⟨_,hm⟩,γ,⟨⟨h₀,ha,hc',⟨D.tangent,D.tangent_mem (hr 1)⟩,?_⟩⟩, (inv_mul_cancel_right _ _).symm⟩
  intro L
  simp only [hγ]
  exact D.power_tangent L

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
