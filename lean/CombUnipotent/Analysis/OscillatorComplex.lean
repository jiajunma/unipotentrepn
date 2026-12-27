import CombUnipotent.Analysis.OscillatorWeightsModel
import CombUnipotent.Analysis.MatrixIntegral

/-!
# Complex seminorms in the coefficient estimate

Take the supremum over the closed complex unit disk after composing each
real seminorm with the corresponding real-linear map. The resulting
continuous complex seminorms are independent of the coefficient family
and of all Cartan parameters, including the two ranks.
-/

noncomputable section
namespace BMSZ.Analysis
open Real Metric

variable {E U K : Type*}
  [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [ContinuousSMul ℂ E]

/-- A continuous real seminorm is dominated by a continuous complex seminorm. -/
theorem complex_majorant (p : Seminorm ℝ E) (hp : Continuous p) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ x, p x ≤ q x := by
  let D := closedBall (0 : ℂ) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have h1 : (1 : ℂ) ∈ D := mem_closedBall_zero_iff.mpr (by simp)
  let q : E → ℝ := fun x ↦ sSup ((fun z : ℂ ↦ p (z • x)) '' D)
  have hc : Continuous q := hD.continuous_sSup (f := fun x z ↦ p (z • x))
    (hp.comp (continuous_snd.smul continuous_fst))
  have he (x : E) {z : ℂ} (hz : z ∈ D) : p (z • x) ≤ q x :=
    le_csSup (hD.bddAbove_image (hp.comp (continuous_id.smul continuous_const)).continuousOn)
      ⟨z,hz,rfl⟩
  have hq (x : E) : p x ≤ q x := by simpa using he x h1
  have h0 : q 0 = 0 := by
    apply le_antisymm _ ((map_zero p).symm.le.trans (hq _))
    apply csSup_le (Set.Nonempty.image _ ⟨1,h1⟩)
    rintro _ ⟨z,_,rfl⟩
    simp
  have hadd (x y : E) : q (x+y) ≤ q x + q y := by
    apply csSup_le (Set.Nonempty.image _ ⟨1,h1⟩)
    rintro _ ⟨z,hz,rfl⟩
    change p (z • (x+y)) ≤ _
    rw [smul_add]
    exact (map_add_le_add p _ _).trans (add_le_add (he x hz) (he y hz))
  have hmul (z : ℂ) (x : E) : q (z • x) ≤ ‖z‖ * q x := by
    by_cases hz : z = 0
    · simp [hz,h0]
    apply csSup_le (Set.Nonempty.image _ ⟨1,h1⟩)
    rintro _ ⟨u,hu,rfl⟩
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hd : u * z / (‖z‖ : ℂ) ∈ D := by
      rw [show D = closedBall (0 : ℂ) 1 from rfl,mem_closedBall_zero_iff,norm_div,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
      exact mem_closedBall_zero_iff.mp hu
    have hs : u • z • x = ‖z‖ • ((u*z / (‖z‖ : ℂ)) • x) := by
      rw [← IsScalarTower.algebraMap_smul ℂ ‖z‖,smul_smul,smul_smul]
      change (u*z) • x = ((‖z‖ : ℂ) * _) • x
      rw [mul_div_cancel₀ _ hn]
    change p (u • z • x) ≤ _
    rw [hs,map_smul_eq_mul,Real.norm_of_nonneg (norm_nonneg z)]
    exact mul_le_mul_of_nonneg_left (he x hd) (norm_nonneg z)
  exact ⟨Seminorm.ofSMulLE q h0 hadd hmul,hc,hq⟩

variable [AddCommGroup U] [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]
  [TopologicalSpace U] [ContinuousSMul ℂ U]
  [TopologicalSpace K] [CompactSpace K] {l : ℕ}

/-- The two complex seminorms work for every coefficient family in normal form. -/
theorem oscillator_coeffBound (A : K → Model l →ₗ[ℝ] Model l)
    (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (u : E →L[ℝ] Model l) (v : U →L[ℝ] Model l) :
    ∃ p : Seminorm ℂ E, ∃ q : Seminorm ℂ U, Continuous p ∧ Continuous q ∧
      ∀ {I : Type*} {n m : ℕ} {c N N' : ℝ} (B : I → Pairing E U)
        (t : I → Coord n) (r : I → Coord m),
      (∀ g x y, InModel A (u x) (v y) c N N' (t g) (r g) (B g x y)) →
        CoeffBound B p q (fun g ↦ exp (joint (c / 2) (c ^ 2) N N' (t g) (r g))) := by
  obtain ⟨P,hP,hPk⟩ := compact_uniform _ (SchwartzMap.continuous_seminorm 0 0) A hc
  obtain ⟨Q,hQ,hQk⟩ := compact_uniform _ (continuous_lOne l) A hc
  obtain ⟨p,hp,hpx⟩ := complex_majorant (P.comp u.toLinearMap) (hP.comp u.continuous)
  obtain ⟨q,hq,hqy⟩ := complex_majorant (Q.comp v.toLinearMap) (hQ.comp v.continuous)
  refine ⟨p,q,hp,hq,?_⟩
  intro I n m c N N' B t r h g x y
  obtain ⟨w,ζ,k,k',hw,hζ,hω⟩ := h g x y
  rw [hω]
  apply (schrodinger_bound w hζ _ _).2.trans
  rw [hw,weightSum_joint,mul_comm (p x * q y),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hPk k _).trans (hpx x)) (exp_pos _).le)
    ((hQk k' _).trans (hqy y)) (apply_nonneg _ _) (mul_nonneg (exp_pos _).le (apply_nonneg _ _))

end BMSZ.Analysis
