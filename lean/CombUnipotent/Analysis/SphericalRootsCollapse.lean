import CombUnipotent.Analysis.SphericalRootsSlice

/-! # Coroot positivity forced by contraction of a single root factor -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology

variable {R : Signature} {n : ℕ} {o : Order R n}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} {C : Triangular.Chart B (ClassicalRoots.w o)}

def Contracts (C : Triangular.Chart B (ClassicalRoots.w o)) (t : Coord R.rank) (x : G) : Prop :=
  Tendsto (fun s : ℝ ↦ axis C (s • t) * x * (axis C (s • t))⁻¹) atTop (𝓝 1)

theorem Contracts.div {t : Coord R.rank} {x y : G}
    (hx : Contracts C t x) (hy : Contracts C t y) : Contracts C t (x * y⁻¹) := by
  unfold Contracts at *
  simpa only [mul_inv_rev,inv_inv,inv_one,mul_one,mul_assoc,inv_mul_cancel_left] using hx.mul hy.inv

namespace Factor
variable (F : Factor C K)

theorem transport {t : Coord R.rank} {x : G}
    (h : Contracts C t ((F.w : G)*x*(F.w : G)⁻¹)) :
    Contracts C (F.root.reflect t) x := by
  unfold Contracts at *
  have he (s : ℝ) : (F.w : G)⁻¹ * (axis C (s • t) * (F.w * x * (F.w : G)⁻¹) *
      (axis C (s • t))⁻¹) * F.w =
      axis C (s • F.root.reflect t) * x * (axis C (s • F.root.reflect t))⁻¹ := by
    have hi := F.reflect (s • t)
    rw [F.root.reflect_smul] at hi
    have hj := congrArg Inv.inv hi
    rw [mul_inv_rev,mul_inv_rev] at hj
    simp only [mul_assoc]
    rw [← mul_assoc (F.w : G)⁻¹ (axis _ _)⁻¹,hj]
    simp only [mul_assoc,inv_mul_cancel]
    rw [← mul_assoc (axis C (s • t)),hi]
    simp only [mul_assoc,inv_mul_cancel_left,mul_one]
  simpa only [he,mul_one,inv_mul_cancel] using
    (h.const_mul (F.w : G)⁻¹).mul_const (F.w : G)

omit [IsTopologicalGroup G] in
theorem expand (t : Coord R.rank) (z : Shell.Space F.root.m F.root.n) :
    axis C t * F.u z * (axis C t)⁻¹ = F.u (Shell.shrink (-F.root.α t) z) := by
  have he : Shell.shrink (F.root.α t) (Shell.shrink (-F.root.α t) z) = z := by
    rcases z with ⟨x,y⟩
    apply Prod.ext <;> funext i <;>
      simp only [Shell.shrink,Prod.map_apply,dilate,← mul_assoc,← exp_add,neg_neg,
        show -(2 * F.root.α t) + -(2 * -F.root.α t) = 0 by ring,neg_add_cancel,exp_zero,one_mul]
  have h := F.scale t (Shell.shrink (-F.root.α t) z)
  rw [he] at h
  change ((C.axis t * F.u z * (C.axis t)⁻¹ : B) : G) = _
  rw [← h,← mul_assoc, mul_inv_cancel_left,mul_inv_cancel_right]

end Factor

namespace Slice
variable {F : Factor C K} (S : Slice F) (D : ANCoordinates B K)

omit [IsTopologicalGroup G] in
include S D in
theorem test (x : Shell.Space F.root.m F.root.n) :
    exp (-2 * F.root.α (C.H (D.β ((F.w : G)*F.u x)))) = Shell.size x := by
  rw [S.read_height D,map_smul,smul_eq_mul,F.root.coroot,← Shell.two_height,sq,← exp_add]
  congr 1
  ring

include S D in
theorem sign {t : Coord R.rank}
    (h : ∀ x, Contracts C t (F.u x : G)) : F.root.α t < 0 := by
  by_contra! he
  let i : Fin F.root.m := ⟨0,F.root.m_pos⟩
  let x : Shell.Space F.root.m F.root.n := ((fun _ ↦ 1),0)
  let f (g : G) := exp (-2 * F.root.α (C.H (D.β ((F.w : G)*g))))
  have hf : Continuous f :=
    (continuous_const.mul (F.root.α.continuous.comp
      (C.H_cont.comp (D.cont_β.comp (continuous_const.mul continuous_id'))))).rexp
  have h₀ : f 1 = 1 := by
    have hb : D.β (F.w : G) = 1 := by simpa using D.read_β (1:B) F.w
    simp only [f,mul_one,hb,C.H_one,map_zero,mul_zero,exp_zero]
  have ht := (hf.tendsto _).comp (h x)
  rw [h₀] at ht
  have hh : (2:ℝ) ≤ 1 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    change 2 ≤ f (ClassicalRoots.axis C (s • t) * F.u x * (ClassicalRoots.axis C (s • t))⁻¹)
    rw [F.expand]
    unfold f
    rw [S.test D]
    let y := Shell.shrink (-F.root.α (s • t)) x
    have hy : 1 ≤ y.1 i := by
      simp only [y,x,Shell.shrink,Prod.map_apply,dilate,mul_one,neg_neg,map_smul,smul_eq_mul]
      exact one_le_exp_iff.mpr (mul_nonneg hs he)
    have hu : 1 ≤ ∑ j, y.1 j ^ 2 := le_trans (one_le_pow₀ hy)
      (Finset.single_le_sum (f := fun j ↦ y.1 j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    change 2 ≤ (1+∑ j, y.1 j ^ 2)^2 + ∑ j, y.2 j ^2
    nlinarith [show 0 ≤ ∑ j, y.2 j ^ 2 by positivity]
  norm_num at hh

include S D in
theorem regular {ξ : Coord R.rank →L[ℝ] ℝ}
    (h : ∀ x, Contracts C (dual ξ) ((F.w : G) * F.u x * (F.w : G)⁻¹)) : 0 < ξ F.root.v := by
  have hs := S.sign D (fun x ↦ F.transport (h x))
  rwa [F.root.reflect_root,neg_lt_zero,F.root.dual_pos] at hs

end Slice
end BMSZ.Analysis.Positive.ClassicalRoots
