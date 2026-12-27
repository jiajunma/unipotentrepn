import CombUnipotent.Analysis.RegularPlaneApprox
import CombUnipotent.Analysis.RegularPlaneCutoff

/-!
# Weak containment for arbitrary unitary representations by compact cutoffs
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (τ : Action G Q)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [dg.IsHaarMeasure] in
theorem translate (dg : Measure G) (φ : G → ℝ) (v w : Q) (g : G) :
    (∫ x, ⟪(φ x : ℂ) • τ x⁻¹ v,(φ (g⁻¹*x) : ℂ) • τ (g⁻¹*x)⁻¹ w⟫_ℂ ∂dg) =
      ((∫ x, φ x * φ (g⁻¹*x) ∂dg : ℝ) : ℂ) * coeff τ v w g := by
  have he (x : G) : ⟪τ x⁻¹ v,τ (g⁻¹*x)⁻¹ w⟫_ℂ = coeff τ v w g := by
    rw [mul_inv_rev,inv_inv,map_mul]
    exact (τ x⁻¹).inner_map_map v (τ g w)
  rw [← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inner_smul_left,inner_smul_right,he,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]
  ring

/-- A single family of scalar cutoffs works simultaneously for every
finite matrix. The representation space need not be finite-dimensional. -/
theorem weak_of_cutoffs (hτ : ∀ v, Continuous (fun g ↦ τ g v)) (ha : Approximation dg) :
    WeakRegular dg τ := by
  intro r v C hC ε he
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i ↦ ‖v i‖)).bddAbove
  have hb (i) : ‖v i‖ ≤ |B| :=
    (hB (Set.mem_range_self i) : ‖v i‖ ≤ B).trans (le_abs_self B)
  have hu (i j g) : ‖coeff τ (v i) (v j) g‖ ≤ |B|^2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(τ g).norm_map,sq]
    exact mul_le_mul (hb i) (hb j) (norm_nonneg _) (abs_nonneg _)
  let δ := (ε/2)/(|B|^2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨φ,hφ,hs,_,hc⟩ := ha C hC δ hd
  let w := fun i x ↦ (φ x : ℂ) • τ x⁻¹ (v i)
  have hw (i) : Continuous (w i) :=
    (Complex.continuous_ofReal.comp hφ).smul ((hτ (v i)).comp continuous_inv)
  have ht (i x) (hx : x ∉ tsupport φ) : w i x = 0 := by
    have hz : φ x = 0 := not_ne_iff.mp fun h ↦ hx (subset_closure h)
    simp [w,hz]
  obtain ⟨R,hR⟩ := approximate dg w hw _ hs ht (half_pos he)
  refine ⟨R,fun i j g hg ↦ ?_⟩
  have hh := hR i j g
  unfold w at hh
  rw [translate] at hh
  rw [← sub_add_sub_cancel (R.entry dg i j g)
    (((∫ x, φ x * φ (g⁻¹*x) ∂dg : ℝ) : ℂ) * coeff τ (v i) (v j) g)]
  refine (norm_add_le _ _).trans ((add_le_add hh ?_).trans (le_of_eq (add_halves ε)))
  rw [← sub_one_mul, norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (hc g hg) (hu i j g) (norm_nonneg _) hd.le).trans ?_
  calc
    _ ≤ δ*(|B|^2+1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = _ := div_mul_cancel₀ _ (by positivity)

theorem Length.weak (L : Length dg) (hτ : ∀ v, Continuous (fun g ↦ τ g v)) :
    WeakRegular dg τ :=
  weak_of_cutoffs τ hτ L.approximation

end BMSZ.Analysis.Positive.RegularPlane
