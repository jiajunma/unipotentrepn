import CombUnipotent.Analysis.ThetaScalarSpan
import CombUnipotent.Howe.Intertwiner

/-!
# A compact column from a single character

Normalize by the actual mass of Haar measure. The one-dimensional
coefficient is used on the whole Schwartz space. The cyclic span is
taken in the original Fréchet topology.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open MeasureTheory BMSZ.Howe OpenCell.Frechet QuotientDual

variable {K G : Type*} [Group K] [Group G] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [NeZero dk]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ} {T : G →* (E →L[ℂ] E)} {v : E}

include dk in
theorem Spans.column (h : Spans r χ T v) (hc : Continuous χ)
    (hr : ∀ w, Continuous fun k ↦ r k w) (hv : ∀ k, r k v = χ k • v)
    (ht : ∀ k g x, r k (T g x) = T g (r k x)) :
    ∃ (p : E →L[ℂ] E) (κ : K → ℂ), p v = v ∧
      (∀ w, p w ∈ (orbit T v).topologicalClosure) ∧
      Continuous κ ∧ FiniteKernel κ ∧
      ∀ w, Represents dk (fun k ↦ κ k • r k w) (p w) := by
  let c : ℂ := dk.real Set.univ
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  let κ (k : K) := c⁻¹ * χ k⁻¹
  have hκ : Continuous κ := continuous_const.mul (hc.comp continuous_inv)
  have hf : FiniteKernel κ := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ({κ} : Set (K → ℂ)))
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨χ a⁻¹, funext fun k ↦ ?_⟩
    simp only [κ, Pi.smul_apply, smul_eq_mul, mul_inv_rev, map_mul, mul_left_comm]
  obtain ⟨p,hp⟩ := compact_average dk (T := fun k ↦ r k) hκ hr
  have := Moment.separating (X := E)
  have he : p v = v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have ha (k : K) : κ k • r k v = c⁻¹ • v := by
      rw [hv,smul_smul]
      dsimp [κ]
      rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    rw [(hp _ L).2]
    simp only [ha,integral_const,map_smul,Complex.real_smul]
    exact smul_inv_smul₀ hn _
  have hdiff (a : K) (x : E) : p (r a x) = χ a • p x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [(hp _ L).2,map_smul,(hp x L).2,← integral_smul,
      ← integral_mul_right_eq_self (μ := dk)
        (fun k ↦ L (κ k • r k (r a x))) a⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change L (κ (k*a⁻¹) • (r (k*a⁻¹) * r a) x) = χ a • L (κ k • r k x)
    have ht' : κ (k*a⁻¹) = χ a * κ k := by
      simp only [κ,mul_inv_rev,inv_inv,map_mul,mul_left_comm]
    rw [← map_mul r,inv_mul_cancel_right,ht',mul_smul,map_smul]
  have hcomm (g : G) (x : E) : p (T g x) = T g (p x) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change L (p (T g x)) = (L.comp (T g)) (p x)
    rw [(hp _ L).2,(hp x _).2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
      change L (κ k • r k (T g x)) = L (T g (κ k • r k x))
      rw [ht,map_smul (T g)])
  refine ⟨p,κ,he,?_,hκ,hf,hp⟩
  let D := (orbit T v).topologicalClosure
  have hD : IsClosed (D : Set E) := isClosed_closure
  have hall : D.comap p.toLinearMap = ⊤ := by
    apply h _ (hD.preimage p.continuous)
    · change p v ∈ D
      rw [he]
      exact Submodule.le_topologicalClosure _ (self_mem_orbit T v)
    · intro a x
      change p (r a x - χ a • x) ∈ D
      rw [map_sub,hdiff,map_smul,sub_self]
      exact D.zero_mem
    intro g w hw
    have hs : D ≤ D.comap (T g).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (fun _ hy ↦
        Submodule.le_topologicalClosure _ (orbit_stable T v g hy))
        (hD.preimage (T g).continuous)
    change p (T g w) ∈ D
    rw [hcomm]
    exact hs (show p w ∈ D from hw)
  intro w
  exact show w ∈ D.comap p.toLinearMap from hall.symm ▸ Submodule.mem_top

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
