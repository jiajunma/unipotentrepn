import CombUnipotent.Analysis.DoubleThreshold

/-!
# Exact value of the rank-one scalar integral in the convergent range
-/

noncomputable section
namespace BMSZ.Analysis.DoubleThreshold
open Real MeasureTheory Set

variable {a D E δ : ℝ}

theorem upper_integral (ha : 0 < a) (hd : 0 < D) (hs : δ < D + E) (R : ℝ) :
    (∫ x in upper R, kernel a D E δ x) =
      exp (-(a * (D+E-δ)) * R) / (a * (D+E-δ)) * (a*D)⁻¹ := by
  have hp := measurePreserving_prod_add (volume : Measure ℝ) volume
  rw [Measure.volume_eq_prod,← hp.setIntegral_preimage_emb
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding, shear_preimage,
    setIntegral_congr_fun (f := fun x : ℝ × ℝ ↦ kernel a D E δ (x.1,x.1+x.2))
      (measurableSet_Ici.prod measurableSet_Ici) (shear_on a D E δ R),
    setIntegral_prod_mul (fun x ↦ exp (-(a * (D+E-δ)) * x)) (fun y ↦ exp (-(a*D) * y))]
  simp only [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi
    (neg_lt_zero.mpr (mul_pos ha (sub_pos.mpr hs))),
    integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos ha hd)),mul_zero,exp_zero,
    neg_div_neg_eq,one_div]

theorem upper_disjoint (R : ℝ) : AEDisjoint volume (upper R) (Prod.swap ⁻¹' upper R) := by
  apply measure_mono_null (t := Set.diagonal ℝ)
  · exact fun _ h ↦ le_antisymm h.1.2 h.2.2
  · have he (x : ℝ) : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
      ext y
      simp [Set.diagonal,eq_comm]
    rw [Measure.volume_eq_prod,Measure.prod_apply measurableSet_diagonal]
    simp [he]

/-- The three denominators correspond to the two axes and the diagonal. -/
theorem integral_eq (ha : 0 < a) (hd : 0 < D) (he : 0 < E) (hs : δ < D + E)
    {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in quadrant R, kernel a D E δ x) =
      exp (-(a * (D+E-δ)) * R) / (a * (D+E-δ)) * ((a*D)⁻¹ + (a*E)⁻¹) := by
  have hp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hm : MeasurableSet (upper R) :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hi := (integrable_iff ha hr).mpr ⟨hd,he,hs⟩
  rw [quadrant_eq,integrableOn_union] at hi
  have hv : Prod.swap ⁻¹' (Prod.swap ⁻¹' upper R) = upper R := by ext; simp
  rw [quadrant_eq,setIntegral_union₀ (upper_disjoint R)
      (hm.preimage measurable_swap).nullMeasurableSet hi.1 hi.2,
    upper_integral ha hd hs,← hp.setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding _ (Prod.swap ⁻¹' upper R),
    hv,mul_add]
  have ht (x : ℝ × ℝ) : kernel a D E δ x.swap = kernel a E D δ x :=
    congrFun (swap a D E δ) x
  simp_rw [ht]
  rw [upper_integral ha he (by rwa [add_comm E D]),add_comm E D]

end BMSZ.Analysis.DoubleThreshold
