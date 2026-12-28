import CombUnipotent.Theory.WavefrontColumnTransform

/-! # Weak smoothness of the vector columns in every invariant direction -/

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

def LeftSmooth (f : G → ℂ) : Prop :=
  ∀ n, Extension.order {d | Direction d} (fun x ↦ f x⁻¹) n

include hp hw hs in
omit [PolynormableSpace ℂ E] [ContinuousSMul ℂ E] [T2Space E]
    [CompleteSpace E] [FirstCountableTopology E] in
theorem smooth {t : G} {x : E} {φ : G → E}
    (r : ∀ h, Frechet.Represents dp (vector W f t x h) (φ h))
    (hl : LeftSmooth f) (L : E →L[ℂ] ℂ) (n : ℕ) :
    Extension.order {d | Direction d} (fun h ↦ L (φ h)) n := by
  let a (p : P) := t⁻¹ * p.val⁻¹
  let b (p : P) := L (W p x)
  have ha : IsProperMap a := (Homeomorph.mulLeft t⁻¹).isProperMap.comp
    ((Homeomorph.inv G).isProperMap.comp hp.isClosedEmbedding_subtypeVal.isProperMap)
  have hb : Continuous b := L.continuous.comp (hw x)
  have ht : HasCompactSupport (fun y ↦ f y⁻¹) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((Homeomorph.inv G).isProperMap.isCompact_preimage hs.isCompact)
    exact fun _ hy ↦ subset_tsupport f hy
  have e : (fun h ↦ L (φ h)) = average dp a b (fun y ↦ f y⁻¹) := by
    funext h
    rw [(r h L).2]
    simp only [average,a,b,vector,entry,map_smul,smul_eq_mul,mul_inv_rev,inv_inv,mul_assoc]
  rw [e]
  exact jets dp ha hb ht (hl n)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
