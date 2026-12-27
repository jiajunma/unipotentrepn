import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationFrechet
import CombUnipotent.Analysis.SymplecticExact

/-! # The strict sequence in Theorem 7.12(d) by full faithfulness -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology
open SectionTen.Moment SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {I : Type} [Fintype I] {H : I → Type} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] {l m n : I → ℕ}
  {G L D : Type} [Group G] [Group L] [Group D]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace D]
  {B : ∀ i, Oscillator (H i × G) (l i)} {C : ∀ i, Oscillator (D × H i) (m i)}
  {O : ∀ i, Oscillator (L × H i) (n i)} {j : G →* L} {ι : D →* L}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact StarExact.IntegralTests Heisenberg.TensorIdentification

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  (π : G →* (E →L[ℂ] E))
  (hs : ∀ i, ∃ X, Splits X (O i) (B i) (C i) j ι)

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  {a : K → L} [MeasurableSpace G] {dg : Measure G} [MeasurableMul G] [dg.IsMulRightInvariant]
  {F : Type} [AddCommGroup F] [Module ℂ F] {J : Pairing E F}
  {R : Type} [Fintype R] {U V X : R → Type}
  [∀ r, AddCommGroup (U r)] [∀ r, Module ℂ (U r)] [∀ r, TopologicalSpace (U r)]
  [∀ r, AddCommGroup (V r)] [∀ r, Module ℂ (V r)] [∀ r, TopologicalSpace (V r)]
  [∀ r, AddCommGroup (X r)] [∀ r, Module ℂ (X r)] [∀ r, UniformSpace (X r)]
  [∀ r, IsUniformAddGroup (X r)] [∀ r, FirstCountableTopology (X r)]
  [∀ r, ContinuousSMul ℂ (X r)] [∀ r, CompleteSpace (X r)]
  {W Z Y : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [FirstCountableTopology W] [PolynormableSpace ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y]
  [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y]
  {σ : ∀ r, L → U r →L[ℂ] U r} {σ' : ∀ r, L → V r →L[ℂ] V r}
  {τ : L →* (W →L[ℂ] W)} {τ' : L → Z →L[ℂ] Z}
  {P : ∀ r, Pairing (U r) (V r)} {Q : Pairing W Z}
  {t : ∀ r, D →* (X r →L[ℂ] X r)} {t' : D →* (Y →L[ℂ] Y)}
  {f : (∀ r, U r) →L[ℂ] W} {p : W →L[ℂ] (∀ i, Full (source (O i)))}

attribute [local instance] StarExact.full_smul
variable [∀ r, PolynormableSpace ℂ (X r)] [PolynormableSpace ℂ Y]
  {K' : Type} [Group K'] [TopologicalSpace K'] [MeasurableSpace K'] [CompactSpace K']
  [BorelSpace K'] [IsTopologicalGroup K'] [T2Space K'] [SecondCountableTopology K']
  {dk' : Measure K'} [IsFiniteMeasure dk'] [dk'.IsMulRightInvariant]
  [dk'.IsOpenPosMeasure] [dk'.IsInvInvariant]
  {i : K' →* D} {Z' : Type} [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace Z']
  {ν : D → Z' →L[ℂ] Z'} {M : Pairing Y Z'}
  {J₀ V₀ : Type} [Fintype J₀] [AddCommGroup V₀] [Module ℂ V₀]
  {A : Paths V₀ D J₀}

include hs in
/-- For arbitrary finite sets of summands and lower signatures, use
the extension theorem on compact finite modules to obtain a closed
embedding and an open map from the smaller lifts onto its cokernel. -/
theorem theorem_7_12_d_of_full
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hP : ∀ r, CompactSource dk a (σ r) (σ' r) (P r))
    (hQ : CompactPair dk a τ τ' Q)
    (hsum : ∀ r, Presents dg (coefficients π J) (P r) (σ r ∘ j) (σ r ∘ ι) (t r))
    (hprincipal : Presents dg (coefficients π J) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hi' : Continuous i) (hc : CompactSource dk' i t' ν M)
    (hst : ∀ r x, Continuous fun g ↦ t r g x)
    (hD : ∀ r, Differential A (t r)) (hD' : Differential A t')
    (hfull : Globalization.OnLayers A i (Globalization.sumAction t) t') :
    ThirdQuotient (piAct (fun r ↦ ⇑(t r))) t'
      (piAct (fun j ↦ ⇑(full (C j) (full (B j) π)))) := by
  refine theorem_7_12_d_of_closed (t := fun r ↦ ⇑(t r)) π hs hsep hP hQ
    hsum hprincipal hi hf hsurj ho hk hp ?_
  refine Globalization.frechet_closed (t := Globalization.sumAction t) ?_ hc
    (Differential.product (t := fun r ↦ ⇑(t r)) hD) hD' hfull
  intro x
  have h : Continuous fun k ↦ (i k)⁻¹ := by
    simpa only [Function.comp_def,map_inv] using hi'.comp continuous_inv
  exact continuous_pi fun r ↦ (hst r (x r)).comp h

end Two
end BMSZ.Analysis.Symplectic
