import CombUnipotent.Analysis.QuaternionFourHCAverage

/-! # Change of variables in one quaternionic coordinate -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open Witt Real Set MeasureTheory MeasureTheory.Measure
open QMat (H pack)
open scoped ENNReal

def prod (u v : H) : H := pack.symm (mul (adj (pack u)) (pack v))
def shiftRow (a c d b : H) : H := prod a b + prod c d

theorem prod_norm (u v : H) : ‖prod u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← pack_size,prod,pack.apply_symm_apply,size_mul,size_adj,pack_size,pack_size,mul_pow]

def rotate {u : H} (hu : u ≠ 0) : H →ₗᵢ[ℝ] H where
  toFun v := ‖u‖⁻¹ • prod u v
  map_add' x y := by simp only [prod,map_add,mul_add_right,smul_add]
  map_smul' t x := by simp only [prod,map_smul,mul_smul_right,RingHom.id_apply,smul_comm t]
  norm_map' v := by
    change ‖‖u‖⁻¹ • prod u v‖ = ‖v‖
    rw [norm_smul,prod_norm,Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),
      ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu),one_mul]

def rotation {u : H} (hu : u ≠ 0) : H ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective (rotate hu)
    (LinearMap.injective_iff_surjective.mp (rotate hu).injective)

theorem rotate_prod {u : H} (hu : u ≠ 0) (v : H) :
    ‖u‖ • rotation hu v = prod u v := by
  change ‖u‖ • ‖u‖⁻¹ • prod u v = _
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]

theorem prod_map {u : H} (hu : u ≠ 0) :
    volume.map (prod u) = ENNReal.ofReal (‖u‖^4)⁻¹ • volume := by
  have h : prod u = (‖u‖ • · : H → H) ∘ rotation hu := funext (fun x ↦ (rotate_prod hu x).symm)
  rw [h,← Measure.map_map (measurable_const_smul _) (rotation hu).measurePreserving.measurable,
    (rotation hu).measurePreserving.map_eq,map_addHaar_smul _ (norm_ne_zero_iff.mpr hu)]
  simp [QMat.H,abs_of_nonneg]

theorem shift_integral {a : H} (ha : a ≠ 0) (c d : H) (f : H → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b : H, f (shiftRow a c d b)) = ENNReal.ofReal (‖a‖^4)⁻¹ * ∫⁻ q : H, f q := by
  let F (q : H) := f (q + prod c d)
  have hp : Measurable (prod a) := by unfold prod mul; fun_prop
  have hF : Measurable F := hf.comp (measurable_id.add measurable_const)
  change (∫⁻ b : H, F (prod a b)) = _
  rw [← lintegral_map hF hp,prod_map ha,lintegral_smul_measure]
  exact congrArg _ (lintegral_add_right_eq_self f (prod c d))

theorem shift_cross (a b c d : H) :
    pack (shiftRow a c d b) = cross ((a,b),(c,d)) := by
  simp only [shiftRow,prod,map_add,pack.apply_symm_apply,cross]

theorem shift_flip (a b c d : H) : cross ((a,b),(c,d)) = cross ((c,d),(a,b)) :=
  add_comm _ _

theorem shift_scalar (a b c d : H) : scalar ((a,b),(c,d)) = shiftRow a c d b 0 := by
  rw [scalar,← shift_cross]
  rfl

theorem scalar_flip (a b c d : H) : scalar ((a,b),(c,d)) = scalar ((c,d),(a,b)) := by
  rw [scalar,shift_flip,scalar]

theorem shift_dev (v : H) :
    dev (pack v) = max |v 1| (max |v 2| |v 3|) := rfl

end BMSZ.Analysis.Principal.Model.QFour.Tube
