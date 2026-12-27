import CombUnipotent.Analysis.IntegralLeviCayley

/-! # The coefficient of a solution of a linear system as a determinant ratio -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}


theorem update_det (v : V) (φ : Module.Dual ℂ V) :
    LinearMap.det (1 + φ.smulRight v) = 1 + φ v := by
  let A : Module.End ℂ V := 1 + φ.smulRight v
  by_cases h : Function.Injective A
  · let g := LinearEquiv.ofInjectiveEndo A h
    have hs : Stable g ⊤ := fun _ _ ↦ Submodule.mem_top
    refine Eq.trans ?_ (Graded.Levi.det_rank_one hs
      (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top) φ (fun _ _ ↦ rfl))
    rw [hs.det]
    exact (det_intertwine _ _ Submodule.topEquiv (fun _ ↦ rfl)).symm
  have hz : LinearMap.det A = 0 := by
    by_contra hn
    exact h ((Module.End.isUnit_iff A).mp ((LinearMap.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr hn))).injective
  have h' := mt (injective_iff_map_eq_zero A).mpr h
  push Not at h'
  obtain ⟨x,hx,hx'⟩ := h'
  change x + φ x • v = 0 at hx
  have ht : φ x ≠ 0 := fun he ↦ hx' (by simpa [he] using hx)
  have he := congrArg φ hx
  rw [map_add,map_smul,smul_eq_mul,map_zero] at he
  change LinearMap.det A = _
  rw [hz]
  exact (mul_left_cancel₀ ht (by rw [mul_zero,mul_add,mul_one,he] :
    φ x * 0 = φ x * (1+φ v)))

theorem det_diff (p q : Module.End ℂ V) (a : ℂ) :
    DifferentiableAt ℂ (fun z ↦ LinearMap.det (side p a z + q)) 0 := by
  let e := Module.finBasis ℂ V
  let M (z) := LinearMap.toMatrix e e (side p a z + q)
  have h (i j) : DifferentiableAt ℂ (fun z ↦ M z i j) 0 := by
    simp only [M,side,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  simp_rw [← LinearMap.det_toMatrix e,Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (differentiableAt_const _).fun_mul (deriv_exists _ (fun i _ ↦ h (σ i) i))

def ratio (p : Module.End ℂ V) (v : V) (φ : Module.Dual ℂ V) (z : ℂ) :=
  LinearMap.det (side p (-(1/2)) z + φ.smulRight v) /
    LinearMap.det (side p (-(1/2)) z) - 1

theorem ratio_eq (v : V) (φ : Module.Dual ℂ V) {z : ℂ}
    (h : LinearMap.det (side p (-(1/2)) z) ≠ 0) :
    ratio p (side p (-(1/2)) z v) φ z = φ v := by
  let A := side p (-(1/2)) z
  have he : A + φ.smulRight (A v) = A ∘ₗ (1 + φ.smulRight v) := by
    apply LinearMap.ext
    intro x
    change A x + φ x • A v = A (x + φ x • v)
    rw [map_add,map_smul]
  rw [ratio,he,LinearMap.det_comp,update_det,mul_div_cancel_left₀ _ h,add_sub_cancel_left]

theorem ratio_deriv (p : Module.End ℂ V) (v : V) (φ : Module.Dual ℂ V) :
    HasDerivAt (fun z ↦ z * ratio p v φ z) (φ v) 0 := by
  have hu : LinearMap.det (side p (-(1/2)) 0) ≠ 0 := by simp [side]
  have he : DifferentiableAt ℂ (ratio p v φ) 0 :=
    ((det_diff p (φ.smulRight v) (-(1/2))).fun_div
      (det_deriv p _).derivative.differentiableAt hu).fun_sub (differentiableAt_const _)
  have h₀ := ratio_eq v φ hu
  simp only [side,zero_mul,zero_smul,add_zero,one_apply_eq_self] at h₀
  simpa only [h₀,one_mul,zero_mul,add_zero] using
    (hasDerivAt_id' (0:ℂ)).fun_mul he.hasDerivAt

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
