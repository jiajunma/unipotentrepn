import CombUnipotent.Analysis.HeisenbergCategory

/-!
# Weyl operators in any model with the prescribed central character

The displacement includes the center. This gives the product of
modulation and translation in that order, with a single phase in the
composition rule. The polynomial seminorm estimate is uniform in the
vector and the exponent may be fixed before a window is selected.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel Real
open OpenCell.Kernel (wt wt_one wt_pos)
open scoped SchwartzMap NNReal InnerProductSpace

variable {l : ℕ}

abbrev Plane (l : ℕ) := E l × E l

def factor (x y : Plane l) := OpenCell.Kernel.phase y.2 (-x.1)

theorem norm_factor (x y : Plane l) : ‖factor x y‖ = 1 :=
  OpenCell.Kernel.phase_norm _ _

def vectorPart (l : ℕ) : Plane l →L[ℝ] Parameters l :=
  let A := (forget l).toContinuousLinearMap
  ((-(√2)⁻¹) • (A.comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (((2 * π / √2) • (A.comp (ContinuousLinearMap.snd ℝ _ _))).prod 0)

theorem displacement_vector (x : Plane l) :
    displacement x = Point.mk 0 0 (displacement x).z * coordinates l (vectorPart l x) := by
  simp only [Point.mul_def,displacement,coordinates,Equiv.coe_fn_mk,vectorPart,
    ContinuousLinearMap.prod_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,neg_smul,zero_add,zero_dot,dot_zero]
  simp

theorem split (a : Point l) :
    a = Point.mk 0 0 (a.z - (displacement (packetParameters l ((coordinates l).symm a))).z) *
      displacement (packetParameters l ((coordinates l).symm a)) := by
  rw [packet_displacement]
  simp [Point.mul_def,coordinates]

theorem displacement_mul (x y : Plane l) :
    displacement x * displacement y =
      Point.mk 0 0 (2 * π * ⟪y.2,-x.1⟫_ℝ) * displacement (x+y) := by
  have h : √2 ≠ (0:ℝ) := (sqrt_pos.mpr (by norm_num)).ne'
  have ht : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [Point.mul_def,displacement,Prod.fst_add,Prod.snd_add,map_add,smul_add,
    neg_add,zero_add,zero_dot,dot_zero,add_dot,dot_add,dot_smul,
    smul_dot,← neg_smul,dot_inner,inner_neg_right]
  congr 1
  field_simp
  nlinarith [congrArg (fun a : ℝ ↦ a * (π * ⟪y.2,x.1⟫_ℝ)) ht]

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {P : Point l →* (F ≃L[ℂ] F)}

theorem mul (h : InCategory P) (x y : Plane l) (v : F) :
    P (displacement x) (P (displacement y) v) =
      factor x y • P (displacement (x+y)) v := by
  change (P (displacement x) * P (displacement y)) v = _
  rw [← map_mul,displacement_mul,map_mul]
  change P (Point.mk 0 0 _) (P (displacement (x+y)) v) = _
  rw [h.center]
  rfl

theorem growth (h : InCategory P) (p : Seminorm ℂ F) (hp : Continuous p) :
    ∃ (k : ℕ) (q : Seminorm ℂ F), Continuous q ∧
      ∀ x : Plane l, ∀ v, p (P (displacement x) v) ≤ wt x ^ k * q v := by
  obtain ⟨k,q,hq,he⟩ := h.growth p hp
  let R : ℝ≥0 := ⟨1+‖vectorPart l‖,by positivity⟩
  refine ⟨k,R^k • q,continuous_const.smul hq,fun x v ↦ ?_⟩
  have hw : wt (vectorPart l x) ≤ (R : ℝ) * wt x := by
    change 1+‖vectorPart l x‖ ≤ (1+‖vectorPart l‖) * (1+‖x‖)
    nlinarith [(vectorPart l).le_opNorm x,norm_nonneg (vectorPart l),norm_nonneg x]
  rw [displacement_vector,map_mul]
  change p (P (Point.mk 0 0 _) (P (coordinates _ _) v)) ≤ _
  rw [h.center,map_smul_eq_mul,norm_chi,one_mul]
  refine (he (vectorPart l x) v).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_pos _).le hw k)
    (apply_nonneg _ _)).trans_eq ?_
  change _ = wt x ^ k * (↑(R^k) * q v)
  rw [mul_pow,NNReal.coe_pow]
  ring

theorem orbit_cont (h : InCategory P) (v : F) :
    Continuous (fun x : Plane l ↦ P (displacement x) v) := by
  have he : Continuous (fun x : Plane l ↦ (coordinates l).symm (displacement x)) := by
    simp only [coordinates,Equiv.coe_fn_symm_mk,displacement,dot]
    fun_prop
  have hc := h.joint.comp (he.prodMk (continuous_const (y := v)))
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using hc

end BMSZ.Analysis.Heisenberg.Weyl
