import CombUnipotent.Analysis.SymplecticSmallerFull
import CombUnipotent.Analysis.StarCompactExact

/-! # The quaternionic exact sequence with the original k−2 summands -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {I : Type*} [Fintype I] {H : I → Type*} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] {l m n : I → ℕ}
  {G L D : Type*} [Group G] [Group L] [Group D]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace D]
  {B : ∀ i, Oscillator (H i × G) (l i)} {C : ∀ i, Oscillator (D × H i) (m i)}
  {O : ∀ i, Oscillator (L × H i) (n i)} {j : G →* L} {ι : D →* L}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact StarExact.IntegralTests Heisenberg.TensorIdentification

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  (π : G →* (E →L[ℂ] E))
  (hs : ∀ i, ∃ X, Splits X (O i) (B i) (C i) j ι)

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  {a : K → L} [MeasurableSpace G] {dg : Measure G} [MeasurableMul G] [dg.IsMulRightInvariant]
  {F : Type*} [AddCommGroup F] [Module ℂ F] {J : Pairing E F}
  {R : Type*} [Fintype R] {U V X : R → Type*}
  [∀ r, AddCommGroup (U r)] [∀ r, Module ℂ (U r)] [∀ r, TopologicalSpace (U r)]
  [∀ r, AddCommGroup (V r)] [∀ r, Module ℂ (V r)] [∀ r, TopologicalSpace (V r)]
  [∀ r, AddCommGroup (X r)] [∀ r, Module ℂ (X r)] [∀ r, UniformSpace (X r)]
  [∀ r, IsUniformAddGroup (X r)] [∀ r, FirstCountableTopology (X r)]
  [∀ r, ContinuousSMul ℂ (X r)] [∀ r, CompleteSpace (X r)]
  {W Z Y : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [FirstCountableTopology W] [PolynormableSpace ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y]
  [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y]
  {σ : ∀ r, L → U r →L[ℂ] U r} {σ' : ∀ r, L → V r →L[ℂ] V r}
  {τ : L →* (W →L[ℂ] W)} {τ' : L → Z →L[ℂ] Z}
  {P : ∀ r, Pairing (U r) (V r)} {Q : Pairing W Z}
  {t : ∀ r, D → X r →L[ℂ] X r} {t' : D → Y →L[ℂ] Y}
  {f : (∀ r, U r) →L[ℂ] W} {p : W →L[ℂ] (∀ i, Full (source (O i)))}

attribute [local instance] StarExact.full_smul

include hs in
theorem theorem_7_12_d_of_closed
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hP : ∀ r, CompactSource dk a (σ r) (σ' r) (P r))
    (hQ : CompactPair dk a τ τ' Q)
    (hsum : ∀ r, Presents dg (coefficients π J) (P r) (σ r ∘ j) (σ r ∘ ι) (t r))
    (hprincipal : Presents dg (coefficients π J) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hC : ClosedImages (piAct t) t') :
    ThirdQuotient (piAct t) t' (piAct (fun i ↦ ⇑(full (C i) (full (B i) π)))) := by
  have hm := (CompactSource.sum hP).compare hQ hsep hi hf
  have ha (g h : G) (x : E) (y : F) :
      coefficients π J g (π h x) y = coefficients π J (g*h) x y := by
    change J (π g (π h x)) y = J (π (g*h) x) y
    rw [map_mul]
    rfl
  have hb (g h : G) (w : W) : (τ ∘ j) g ((τ ∘ j) h w) = (τ ∘ j) (g*h) w := by
    simp only [Function.comp_apply,map_mul]
    rfl
  have hz := (Presents.sum hsum).exact (ρ := fullBlock O ∘ j) (τ := fullBlock O ∘ ι)
    hprincipal hm hC (fun g ↦ hf (j g)) (fun k ↦ hf (ι k)) hsurj ho hk
    (fun g ↦ hp (j g)) (fun k ↦ hp (ι k)) ha hb (block_commutes hs)
  obtain ⟨e,he⟩ := smaller_full π hs
  exact hz.change e he

end Two
end BMSZ.Analysis.Symplectic
