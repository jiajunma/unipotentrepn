import CombUnipotent.Analysis.StarCompactSource

/-! # The three isomorphisms in Theorem 7.12 -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual


open IntegralTests

variable {G D H K E F : Type*} [Group H] [Group K] [MeasurableSpace K] [TopologicalSpace K]
  [CompactSpace K] [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsOpenPosMeasure] {i : K → H} {j : G → H} {l : D → H}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] {A : G → Pairing E F}
  {I J : Type*} [Fintype I] [Fintype J] {U V X : I → Type*} {W Z Y : J → Type*}
  [∀ r, AddCommGroup (U r)] [∀ r, Module ℂ (U r)] [∀ r, TopologicalSpace (U r)]
  [∀ r, AddCommGroup (V r)] [∀ r, Module ℂ (V r)] [∀ r, TopologicalSpace (V r)]
  [∀ r, AddCommGroup (X r)] [∀ r, Module ℂ (X r)] [∀ r, TopologicalSpace (X r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module ℂ (W r)] [∀ r, TopologicalSpace (W r)]
  [∀ r, AddCommGroup (Z r)] [∀ r, Module ℂ (Z r)] [∀ r, TopologicalSpace (Z r)]
  [∀ r, AddCommGroup (Y r)] [∀ r, Module ℂ (Y r)] [∀ r, TopologicalSpace (Y r)]
  {π : ∀ r, H → U r →L[ℂ] U r} {σ : ∀ r, H → V r →L[ℂ] V r}
  {τ : ∀ r, H → W r →L[ℂ] W r} {ρ : ∀ r, H → Z r →L[ℂ] Z r}
  {B : ∀ r, Pairing (U r) (V r)} {C : ∀ r, Pairing (W r) (Z r)}
  {t : ∀ r, D → X r →L[ℂ] X r} {s : ∀ r, D → Y r →L[ℂ] Y r}

/-- Index the first family by the Rallis summands in Lemma 7.9
and the second family by the inducing characters. The input
isomorphism only concerns the ambient group. -/
theorem theorem_7_12_abc_compact
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (b : ∀ r, CompactSource dk i (π r) (σ r) (B r))
    (c : ∀ r, CompactPair dk i (τ r) (ρ r) (C r))
    (P : ∀ r, Presents dg A (B r) (π r ∘ j) (π r ∘ l) (t r))
    (Q : ∀ r, Presents dg A (C r) (τ r ∘ j) (τ r ∘ l) (s r))
    (e : (∀ r, U r) ≃L[ℂ] (∀ r, W r))
    (he : ∀ h u, e (piAct π h u) = piAct τ h (e u)) :
    ∃ φ : (∀ r, X r) ≃L[ℂ] (∀ r, Y r), ∀ k x, φ (piAct t k x) = piAct s k (φ x) := by
  have ht := (CompactSource.sum b).compare (f := e.toContinuousLinearMap)
    (CompactPair.sum c) hsep e.injective he
  exact (Presents.sum P).equiv (Presents.sum Q) e ht
    (fun g ↦ he (j g)) (fun k ↦ he (l k))
end BMSZ.Analysis.StarExact
