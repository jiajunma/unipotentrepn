import CombUnipotent.Analysis.IntegralCycleStarLift

/-! # Normalization on both kernels follows from the vacuum formulas -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}


theorem grade_kernel {j : H} (h : t.rep j = 1) :
    gradeDet C (t.rep j) 1 = 1 :=
  detOn_id (fun x _ ↦ by rw [h];rfl)

omit [FiniteDimensional ℂ V] in
theorem normal_source (v : Vacuum s t γ w z η ν) : Normal s η := by
  intro i hi
  have h := v.left i
  have hv := congrArg η (inv_mul_cancel i)
  rw [map_mul,map_one] at hv
  split at h
  · rw [h.2,mul_one] at hv
    exact hv.trans h.1.symm
  split at h
  · rw [h.2,mul_one] at hv
    rw [h.1,grade_kernel hi,one_zpow,hv]
  next hγ =>
    have hb : γ = .Bplus ∨ γ = .Bminus := by cases γ <;> simp_all
    have hh := half_add (char_nonzero η i) (v.odd_target hb)
    rw [h.2,grade_kernel hi,one_zpow] at hh
    rw [h.1]
    exact mul_right_cancel₀ (char_nonzero η i) (hv.trans hh.symm)

omit [FiniteDimensional ℂ W] in
theorem normal_target (v : Vacuum s t γ w z η ν) : Normal (dualCover t) ν := by
  intro j hj
  have hi : t.rep j⁻¹ = 1 := by rw [map_inv,show t.rep j = 1 from hj,inv_one]
  change ν j⁻¹ = t.vacuum j⁻¹
  have h := v.right j⁻¹
  split at h
  · split at h
    next hγ =>
      have hh := half_add (char_nonzero ν j⁻¹)
        (show (-((w.1:ℤ)-w.2)) % 2 = 1 by have := v.odd_source hγ;omega)
      have h₂ := h.2.trans (grade_kernel hi)
      rw [h₂,one_zpow] at hh
      rw [h.1]
      exact mul_right_cancel₀ (char_nonzero ν j⁻¹) ((pow_two _).symm.trans (h₂.trans hh.symm))
    rw [h.1,h.2,grade_kernel hi,one_zpow]
  exact h.2.trans h.1.symm

theorem star_normals (v : BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal.StarVacuum s t) : Normal s 1 ∧ Normal (dualCover t) 1 := by
  rcases D.d_cases with h|h
  · exact ⟨normal_source (v.dStar h),normal_target (v.dStar h)⟩
  exact ⟨normal_source (v.cStar h),normal_target (v.cStar h)⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
