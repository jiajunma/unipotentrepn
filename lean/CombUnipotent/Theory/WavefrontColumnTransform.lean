import CombUnipotent.Theory.WavefrontColumnVector

/-! # The left parabolic covariance of every column -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {P : Subgroup G} (hp : IsClosed (P : Set G))
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [ContinuousSMul ℂ E] [T2Space E] [CompleteSpace E]
    [FirstCountableTopology E]
    {W : P →* (E →L[ℂ] E)} (hw : ∀ x, Continuous (fun p ↦ W p x))
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] (dp : Measure P) [dp.IsHaarMeasure]

omit [T2Space G] [ContinuousSMul ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem transform {t : G} {x : E} {φ : G → E}
    (r : ∀ h, Frechet.Represents dp (vector W f t x h) (φ h))
    (a : P) (h : G) : φ (a.val*h) = W a (φ h) := by
  apply Frechet.Represents.unique (r _)
  intro L
  have h₀ := (r h) (L.comp (W a))
  refine ⟨((r (a.val*h)) L).1,?_⟩
  apply h₀.2.trans
  rw [← integral_mul_left_eq_self (fun p ↦ L (vector W f t x (a.val*h) p)) a]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  simp only [vector,entry,Subgroup.coe_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left,
    map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,map_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
