import CombUnipotent.Analysis.SpFourHCLower

/-! # The rank-two spherical profile defined by the compact flag integral -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Real MeasureTheory MeasureTheory.Measure
open QFour (E U)

def dk : Measure K := haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance : dk.IsHaarMeasure := by unfold dk; infer_instance
instance : IsProbabilityMeasure dk where
  measure_univ := haarMeasure_self

def spherical (g : G) : ℝ := ∫ k : K, weight (g * k.val) ∂dk

def xi (t : Coord 2) : ℝ :=
  if t 1 ≤ t 0 ∧ 0 ≤ t 1 then spherical (a t) else exp (-rho (2/2) 4 7 t)

theorem xi_eq {t : Coord 2} (ht : Sorted t) : xi t = spherical (a t) :=
  ite_eq_left ht

theorem xi_coord (g : G) : xi (coord g) = spherical (a (coord g)) := xi_eq (sorted g)

theorem rho_eq {t : Coord 2} (ht : Sorted t) : rho (2/2) 4 7 t = 7*t 0 + 3*t 1 := by
  simp only [rho,mass,moment,Fin.sum_univ_two,abs_of_nonneg (ht.2.trans ht.1),
    abs_of_nonneg ht.2]
  norm_num
  ring

theorem xi_lower (t : Coord 2) : exp (-rho (2/2) 4 7 t) ≤ xi t := by
  by_cases ht : Sorted t
  · rw [xi_eq ht,rho_eq ht,spherical]
    have h : Continuous (fun k : K ↦ weight (a t * k.val)) :=
      weight_cont.comp (continuous_const.mul continuous_subtypeVal)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (μ := dk) (exp (-(7*t 0+3*t 1))))
        (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (chamber_lower ht)
  · exact le_of_eq (ite_eq_right ht).symm

theorem weight_left (k : K) (g : G) : weight (k.val*g) = weight g := by
  have he (x y) : form (act k.val x) (act k.val y) = form x y := compact_form k x y
  simp only [weight,firstSq,areaSq,secondSq,act_mul,dot_compact,he]

theorem spherical_compact (k l : K) (g : G) :
    spherical (k.val * g * l.val) = spherical g := by
  have h (j : K) : weight (k.val * g * l.val * j.val) = weight (g * (l*j).val) := by
    rw [Subgroup.coe_mul,mul_assoc,mul_assoc,weight_left]
  unfold spherical
  simp only [h]
  exact integral_mul_left_eq_self (fun j : K ↦ weight (g * j.val)) l

theorem spherical_eq (g : G) : spherical g = xi (coord g) := by
  obtain ⟨k,l,e⟩ := kak g
  rw [xi_coord]
  conv_lhs => rw [e,spherical_compact]

theorem spherical_inv (g : G) : spherical g⁻¹ = spherical g := by
  obtain ⟨k,l,e⟩ := kak g
  have he (t : Coord 2) : (a t)⁻¹ = a (-t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [a,a,← block_mul,Prod.mk_mul_mk,Pi.neg_apply,Pi.neg_apply,
      QMat.sp.a_mul,QMat.sp.a_mul,add_neg_cancel,add_neg_cancel,QMat.sp.a_zero]
    exact block_one
  rw [e,mul_inv_rev,mul_inv_rev,← mul_assoc,he,← Subgroup.coe_inv,← Subgroup.coe_inv,
    spherical_compact,spherical_compact,spherical_eq,spherical_eq,coord_axis,coord_axis]
  simp only [Pi.neg_apply,abs_neg]

end BMSZ.Analysis.Principal.Model.SpFour
