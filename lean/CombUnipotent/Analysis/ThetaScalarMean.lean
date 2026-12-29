import CombUnipotent.Analysis.ThetaScalarSpan

/-!
# Reducing a compact grade to its character vectors

Averaging stays inside the chosen closed subspace and represents
the same class modulo character differences up to the Haar mass.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open MeasureTheory BMSZ.Howe OpenCell.Frechet

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [NeZero dk]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ}

include dk in
theorem reduce_grade (hc : Continuous χ) (hr : ∀ x, Continuous fun k ↦ r k x)
    {D U : Submodule ℂ E} (hd : IsClosed (D : Set E)) (hu : IsClosed (U : Set E))
    (hs : ∀ k x, x ∈ D → r k x ∈ D) (hχ : ∀ k x, r k x - χ k • x ∈ U)
    (hf : ∀ x ∈ D, (∀ k, r k x = χ k • x) → x ∈ U) : D ≤ U := by
  obtain ⟨A,ha⟩ := compact_average dk (T := fun k ↦ r k⁻¹) hc
    (fun x ↦ (hr x).comp continuous_inv)
  intro x hx
  have := Moment.separating (X := E)
  have hm : A x ∈ D := represents_mem (ha x) hd fun k ↦ D.smul_mem _ (hs _ _ hx)
  have hz : A x ∈ U := by
    refine hf _ hm fun a ↦ ?_
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change (L.comp (r a)) (A x) = L (χ a • A x)
    rw [(ha x _).2, map_smul, (ha x L).2, ← integral_smul,
      ← integral_mul_right_eq_self (μ := dk)
        (fun k ↦ (L.comp (r a)) (χ k • r k⁻¹ x)) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change L (r a (χ (k*a) • r (k*a)⁻¹ x)) = χ a • L (χ k • r k⁻¹ x)
    rw [map_smul (r a),map_mul χ,mul_comm (χ k),mul_smul,← map_smul L]
    change L (χ a • χ k • (r a * r (k*a)⁻¹) x) = _
    rw [← map_mul r,mul_inv_rev,mul_inv_cancel_left]
  have := Moment.separating_quotient hu
  have hzero : U.mkQL x = 0 := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [map_zero]
    let f := L.comp U.mkQL
    have he (k : K) : f (χ k • r k⁻¹ x) = f x := by
      have ht := U.smul_mem (χ k) (hχ k⁻¹ x)
      rw [smul_sub,smul_smul,← map_mul,mul_inv_cancel,map_one,one_smul] at ht
      exact congrArg L ((Submodule.Quotient.eq U).mpr ht)
    have h := (ha x f).2
    have hf₀ : f (A x) = 0 :=
      (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr hz)).trans (map_zero _)
    simp only [hf₀,he,integral_const] at h
    exact (smul_eq_zero.mp h.symm).resolve_left measureReal_univ_pos.ne'
  exact (Submodule.Quotient.mk_eq_zero U).mp hzero

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
