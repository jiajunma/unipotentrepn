import CombUnipotent.Analysis.IntegralFockNormalize

/-! # Reversing one-parameter subgroups through a finite covering -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

variable {G : Type*} [Group G] [TopologicalSpace G] {σ : G →* C.realGroup}
  {γ : ℝ → G}

/-- The original real curve and a first-order computation on the defining space. -/
structure Axis (σ : G →* C.realGroup) (γ : ℝ → G) where
  zero : γ 0 = 1
  add : ∀ a b, γ (a+b) = γ a * γ b
  cont : Continuous γ
  Z : C.p
  tangent : ∀ L : Module.Dual ℂ (Module.End ℂ E),
    HasDerivAt (fun t ↦ L (σ (γ t)).val.toLinearMap) (L Z.val) 0

namespace Axis

variable (A : Axis σ γ)

include A in
theorem inverse (t : ℝ) : γ (-t) = (γ t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← A.add,neg_add_cancel,A.zero])

def matrix (_A : Axis σ γ) (t : ℝ) : Module.End ℂ E :=
  (σ (γ t)).val.toLinearMap

theorem matrix_zero : A.matrix 0 = 1 := by rw [matrix,A.zero,map_one]; rfl
theorem matrix_add (s t : ℝ) : A.matrix (s+t) = A.matrix s * A.matrix t := by
  rw [matrix,A.add,map_mul]; rfl

variable [FiniteDimensional ℂ E]

private theorem product {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (f : ℝ → Y) (z : Y)
    (h : ∀ L : Module.Dual ℂ Y, HasDerivAt (fun t ↦ L (f t)) (L z) 0)
    (B : Y →ₗ[ℂ] Y →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ B (f t) (f t)) (B z (f 0) + B (f 0) z) 0 := by
  let b := finBasis ℂ Y
  have e (x y) : B x y = ∑ j, b.coord j x * B (b j) y := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Basis.coord_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
  have ht := HasDerivAt.fun_sum (u := univ) (fun j _ ↦
    (h (b.coord j)).mul (h (B (b j))))
  simpa only [← e,Finset.sum_add_distrib,Pi.mul_apply] using ht

theorem matrix_reflect (t : ℝ) : A.matrix t * C.L * A.matrix t = C.L := by
  have hd (L : Module.Dual ℂ (Module.End ℂ E)) :
      HasDerivAt (fun t ↦ L (A.matrix t * C.L * A.matrix t)) 0 0 := by
    let B : Module.End ℂ E →ₗ[ℂ] Module.End ℂ E →ₗ[ℂ] ℂ :=
      LinearMap.mk₂ ℂ (fun X Y ↦ L (X * C.L * Y))
        (by intros; simp only [add_mul,map_add])
        (by intros; simp only [smul_mul_assoc,map_smul,smul_eq_mul])
        (by intros; simp only [mul_add,map_add])
        (by intros; simp only [mul_smul_comm,map_smul,smul_eq_mul])
    have h : A.Z.val * C.L + C.L * A.Z.val = 0 := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,mul_apply_eq_comp,LinearMap.zero_apply,C.L_eq_phase_S,
        map_smul,A.Z.prop.2,smul_neg,add_neg_cancel]
    have he := product A.matrix A.Z.val A.tangent B
    have hb : B A.Z.val (A.matrix 0) + B (A.matrix 0) A.Z.val = 0 := by
      change L (_ * _ * _) + L (_ * _ * _) = _
      rw [A.matrix_zero,mul_one,one_mul,← map_add,h,map_zero]
    rw [hb] at he
    exact he
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  let f (u : ℝ) := L (A.matrix u * C.L * A.matrix u)
  have hf (u) : HasDerivAt f 0 u := by
    let B := L.comp ((LinearMap.mul ℂ _ (A.matrix u)).comp ((LinearMap.mul ℂ _).flip (A.matrix u)))
    have he : HasDerivAt (fun s ↦ f (u+s)) 0 (u-u) := by
      rw [sub_self]
      have eq (s) : f (u+s) = B (A.matrix s * C.L * A.matrix s) := by
        change L (A.matrix (u+s) * C.L * A.matrix (u+s)) =
          L (A.matrix u * (A.matrix s * C.L * A.matrix s * A.matrix u))
        rw [show A.matrix (u+s) * C.L = A.matrix u * A.matrix s * C.L by rw [A.matrix_add]]
        rw [add_comm u s,A.matrix_add]
        simp only [mul_assoc]
      simp only [eq]
      exact hd B
    simpa only [add_sub_cancel] using he.comp_sub_const u u
  rw [map_sub,sub_eq_zero]
  simpa only [f,A.matrix_zero,one_mul,mul_one] using
    is_const_of_deriv_eq_zero (f := f) (fun u ↦ (hf u).differentiableAt)
      (fun u ↦ (hf u).deriv) t 0


include A in
theorem reverse (t : ℝ) (x : E) :
    (σ (γ t)).val (C.L x) = C.L ((σ (γ (-t))).val x) := by
  have h := DFunLike.congr_fun (A.matrix_reflect t) (A.matrix (-t) x)
  simp only [mul_apply_eq_comp] at h
  rw [← mul_apply_eq_comp (A.matrix t) (A.matrix (-t)),← A.matrix_add,add_neg_cancel,
    A.matrix_zero,one_apply_eq_self] at h
  exact h

variable [IsTopologicalGroup G] [T1Space G]

include A in
theorem conjugate {k : G} (hk : (σ k).val.toLinearMap = C.L) [Finite σ.ker] (t : ℝ) :
    k * γ t = γ (-t) * k := by
  let d (u : ℝ) := γ u * k * γ u * k⁻¹
  have hm (u) : d u ∈ σ.ker := by
    unfold d
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,mul_inv_eq_one]
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    change A.matrix u * (σ k).val.toLinearMap * A.matrix u = (σ k).val.toLinearMap
    rw [hk,A.matrix_reflect]
  have hc : Continuous d := ((A.cont.mul continuous_const).mul A.cont).mul continuous_const
  let f := fun u ↦ (⟨d u,hm u⟩ : σ.ker)
  have he : f t = f 0 := (isPreconnected_range (hc.subtype_mk hm)).subsingleton
    (Set.mem_range_self t) (Set.mem_range_self 0)
  have h : γ t * k * γ t * k⁻¹ = 1 := by
    change d t = 1
    rw [show d t = d 0 from congrArg Subtype.val he]
    simp [d,A.zero]
  rw [A.inverse,eq_inv_mul_iff_mul_eq,← mul_assoc]
  exact mul_inv_eq_one.mp h

end Axis
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
