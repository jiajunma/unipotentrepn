import CombUnipotent.Howe.VacuumColumn

/-!
# Compact character projections

Both translation identities are needed. A test functional transforming
like the character is unchanged when evaluated on the projection.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open MeasureTheory BMSZ.Howe OpenCell.Frechet

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
  [NeZero dk] {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E]
  [CompleteSpace E] {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ}

include dk in
theorem average (hc : Continuous χ) (hr : ∀ w, Continuous fun k ↦ r k w) :
    ∃ p : E →L[ℂ] E, (∀ k x, r k (p x) = χ k • p x) ∧
      (∀ k x, p (r k x) = χ k • p x) ∧
      (∀ x, (∀ k, r k x = χ k • x) → p x = x) ∧
      ∀ L : E →L[ℂ] ℂ, (∀ k x, L (r k x) = χ k • L x) → ∀ x, L (p x) = L x := by
  let c : ℂ := dk.real Set.univ
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  let κ (k : K) := c⁻¹ * χ k⁻¹
  have hκ : Continuous κ := continuous_const.mul (hc.comp continuous_inv)
  obtain ⟨p,hp⟩ := compact_average dk (T := fun k ↦ r k) hκ hr
  have := Moment.separating (X := E)
  have htest (L : E →L[ℂ] ℂ) (x) (h : ∀ k, L (r k x) = χ k • L x) :
      L (p x) = L x := by
    have he (k : K) : L (κ k • r k x) = c⁻¹ • L x := by
      have he : κ k * χ k = c⁻¹ := by
        dsimp [κ]
        rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
      rw [map_smul,h,smul_smul,he]
    rw [(hp _ L).2]
    simp only [he,integral_const,Complex.real_smul]
    exact smul_inv_smul₀ hn _
  refine ⟨p,?_,?_,?_,fun L h x ↦ htest L x (fun k ↦ h k x)⟩
  · intro a x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change (L.comp (r a)) (p x) = L (χ a • p x)
    rw [(hp x _).2,map_smul,(hp x L).2,← integral_smul,
      ← integral_mul_left_eq_self (μ := dk)
        (fun k ↦ (L.comp (r a)) (κ k • r k x)) a⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    have ht : κ (a⁻¹*k) = χ a * κ k := by
      simp only [κ,mul_inv_rev,inv_inv,map_mul,mul_left_comm,mul_comm]
    simp only [ContinuousLinearMap.comp_apply,ht,map_smul]
    change (χ a * κ k) • L ((r a * r (a⁻¹*k)) x) = _
    rw [← map_mul r,mul_inv_cancel_left,mul_smul]
  · intro a x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [(hp _ L).2,map_smul,(hp x L).2,← integral_smul,
      ← integral_mul_right_eq_self (μ := dk)
        (fun k ↦ L (κ k • r k (r a x))) a⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change L (κ (k*a⁻¹) • (r (k*a⁻¹) * r a) x) = χ a • L (κ k • r k x)
    have ht : κ (k*a⁻¹) = χ a * κ k := by
      simp only [κ,mul_inv_rev,inv_inv,map_mul,mul_left_comm]
    rw [← map_mul r,inv_mul_cancel_right,ht,mul_smul,map_smul]
  intro x h
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact htest L x fun k ↦ by rw [h,map_smul]

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
