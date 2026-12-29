import CombUnipotent.Howe.Average

/-!
# Haar averages on a complete locally convex space

Use the actual Haar measure, of arbitrary positive mass. The formula
for the normalized projection is tested against all continuous linear
functionals. Translation on the left gives fixed vectors. Translation
on the right gives descent through the quotient.
-/

noncomputable section
namespace BMSZ.Howe.CompactSource
open Analysis Analysis.SectionTen MeasureTheory
open scoped Classical

variable {K E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
  [NeZero dk] [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  (r : K →* (E →L[ℂ] E))

theorem normalized_mean (hr : ∀ x, Continuous fun k ↦ r k x) :
    ∃ p : E →L[ℂ] E,
      (∀ x (L : E →L[ℂ] ℂ), (∫ k, L (r k x) ∂dk) = (dk.real Set.univ : ℂ) • L (p x)) ∧
      (∀ k x, r k (p x) = p x) ∧ (∀ k x, p (r k x) = p x) := by
  let c : ℂ := dk.real Set.univ
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  obtain ⟨q,hq⟩ := compact_average dk (κ := fun _ ↦ (1 : ℂ)) continuous_const hr
  have eq (x) (L : E →L[ℂ] ℂ) : L (q x) = ∫ k, L (r k x) ∂dk := by
    simpa only [one_smul] using (hq x L).2
  have := Moment.separating (X := E)
  refine ⟨c⁻¹ • q,fun x L ↦ ?_,fun a x ↦ ?_,fun a x ↦ ?_⟩
  · change _ = c • L (c⁻¹ • q x)
    rw [map_smul,smul_inv_smul₀ hn,eq]
  · change r a (c⁻¹ • q x) = c⁻¹ • q x
    rw [map_smul]
    congr 1
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change (L.comp (r a)) (q x) = L (q x)
    rw [eq,eq]
    exact (integral_congr_ae (Filter.Eventually.of_forall (fun k ↦
      congrArg L (show r a (r k x) = r (a*k) x by rw [map_mul];rfl)))).trans
      (integral_mul_left_eq_self (μ := dk) (fun k ↦ L (r k x)) a)
  change c⁻¹ • q (r a x) = c⁻¹ • q x
  congr 1
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [eq,eq]
  exact (integral_congr_ae (Filter.Eventually.of_forall (fun k ↦
    congrArg L (show r k (r a x) = r (k*a) x by rw [map_mul];rfl)))).trans
    (integral_mul_right_eq_self (μ := dk) (fun k ↦ L (r k x)) a)

end BMSZ.Howe.CompactSource
