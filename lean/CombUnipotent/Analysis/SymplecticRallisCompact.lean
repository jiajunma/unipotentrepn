import CombUnipotent.Analysis.SymplecticFullAverages
import CombUnipotent.Analysis.StarCompactRestriction
import CombUnipotent.Analysis.StarCompactTwist

/-! # Compact averages on both members of the ambient Rallis pairing -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

open Heisenberg.TensorIdentification StarExact
open SectionTen.Moment
namespace Two

variable {l m n : ℕ} {H G L : Type*} [Group H] [Group G] [Group L]
  [TopologicalSpace H] [TopologicalSpace L]
  {O : Oscillator (L × H) n}
  {X : Product l m ≃L[ℂ] Model n} {j : G →* L}
  [MeasurableSpace H] {dh : Measure H}
  {P : Pairing (Product l m) (Product l m)}
  (A : Ambient (move X O j) P dh)
attribute [local instance] model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

omit [MeasurableSpace H] in
theorem trivial_strong (O : Oscillator (L × H) n) (x : Full (source O)) :
    Continuous fun g ↦ trivialAction O g x := by
  obtain ⟨z,rfl⟩ := (relations (source O)).mkQ_surjective x
  exact (relations (source O)).continuous_mkQ.comp ((O.strong z).comp
    (continuous_id.prodMk continuous_const))

theorem ambient_right_strong (v : Product l m ⧸ P.flip.ker) :
    Continuous fun g ↦ A.right g v := by
  obtain ⟨z,rfl⟩ := P.flip.ker.mkQ_surjective v
  let y := dual X z
  change Continuous fun g : L ↦ P.flip.ker.mkQ ((dual X).symm
    (bar ((O.atPoint (g⁻¹,1)⁻¹).op (bar y))))
  simp only [Prod.inv_mk,inv_inv,inv_one]
  exact P.flip.ker.continuous_mkQ.comp ((dual X).symm.continuous.comp
    (bar.continuous.comp ((O.strong (bar y)).comp (continuous_id.prodMk continuous_const))))

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousInv K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] {i : K →* L}

theorem compact_of_ambient (hi : Continuous i)
    {B : Pairing (Full (source O)) (Product l m ⧸ P.flip.ker)}
    (h : QuotientDual.Paired (trivialAction O) A.right B)
    (χ : L →* ℂ) (hχ : Continuous χ) :
    CompactAverages dk i (weighted χ (trivialAction O)) (weightedDual χ A.right) B := by
  have hs (v) : Continuous fun k ↦ weightedDual χ A.right (i k) v := by
    have hc : Continuous fun k ↦ (i k)⁻¹ := by
      simpa only [Function.comp_def,map_inv] using hi.comp continuous_inv
    exact (hχ.comp hc).smul ((ambient_right_strong A v).comp hi)
  have ht (x) : Continuous fun k ↦ weighted χ (trivialAction O) (i k)⁻¹ x := by
    have hc : Continuous fun k ↦ (i k)⁻¹ := by
      simpa only [Function.comp_def,map_inv] using hi.comp continuous_inv
    exact (hχ.comp hc).smul ((trivial_strong O x).comp hc)
  refine ⟨⟨weighted_paired χ h,accepts_quotient P.flip.ker hs,hs,?_⟩,ht,
    accepts_quotient (relations (source O)) ht⟩
  intro v
  simp [weightedDual]

end Two
end BMSZ.Analysis.Symplectic
