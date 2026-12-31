import CombUnipotent.Analysis.HeisenbergWeylAverage

/-! # Covariance of the Weyl synthesis map -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel MeasureTheory FourierTransform Filter
open scoped SchwartzMap InnerProductSpace

variable {l : ℕ}

theorem amplitude_packet (g f : 𝓢(E l,ℂ)) (x y : Plane l) :
    amplitude g (packet f x) (x+y) = factor x y * amplitude g f y := by
  simp only [amplitude,← SchwartzMap.fourier_coe,Real.fourier_eq,Prod.fst_add,Prod.snd_add]
  rw [← integral_add_left_eq_self _ x.1,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have e : -⟪x.1+t,x.2+y.2⟫_ℝ + ⟪x.2,x.1+t⟫_ℝ =
      ⟪y.2,-x.1⟫_ℝ + -⟪t,y.2⟫_ℝ := by
    rw [real_inner_comm _ x.2,inner_add_right,inner_neg_right,real_inner_comm x.1 y.2,
      inner_add_left _ _ y.2]
    ring
  have he := congrArg (fun a ↦ (Real.fourierChar a : ℂ)) e
  simp only [AddChar.map_add_eq_mul,Circle.coe_mul] at he
  simp only [factor,window_apply,packet_apply,OpenCell.Kernel.phase,Circle.smul_def,
    smul_eq_mul,add_sub_cancel_left,add_sub_add_left_eq_sub]
  linear_combination f t * g (t-y.1) * he

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F] {P : Point l →* (F ≃L[ℂ] F)}
  (h : InCategory P)

theorem packet_move (g f : 𝓢(E l,ℂ)) (u : F) (x : Plane l) :
    synthesize h g u (packet f x) = P (displacement x) (synthesize h g u f) := by
  refine dual_ext fun L ↦ ?_
  let M := L.comp (P (displacement x)).toContinuousLinearMap
  change L (average h g (packet f x) u) = M (average h g f u)
  rw [(applied h _ _ _ L).2,(applied h _ _ _ M).2]
  have : (volume : Measure (Plane l)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; constructor
  rw [← integral_add_left_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [M,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,amplitude_packet,
    mul h,map_smul,smul_eq_mul]
  ring

/-- An intertwining operator out of the same Schwartz model as the one
used in the paper, defined for every choice of window and vector. -/
def intertwiner (g : 𝓢(E l,ℂ)) (u : F) : Model l →L[ℂ] F :=
  (synthesize h g u).comp (lift l).toContinuousLinearMap

theorem intertwines (g : 𝓢(E l,ℂ)) (u : F) (a : Point l) (v : Model l) :
    intertwiner h g u (rho a v) = P a (intertwiner h g u v) := by
  rw [split a,rho_mul,rho_center,map_smul,map_mul]
  change _ = P (Point.mk 0 0 _) (P (displacement _) _)
  rw [h.center]
  simp only [intertwiner,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    displacement_apply,packet_move]

end BMSZ.Analysis.Heisenberg.Weyl
