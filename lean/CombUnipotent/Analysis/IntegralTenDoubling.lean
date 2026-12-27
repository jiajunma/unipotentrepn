import CombUnipotent.Analysis.IntegralTenAssemble
import CombUnipotent.Analysis.IntegralTenABC
import CombUnipotent.Analysis.StarGenerationCycle

/-! # The two doubling arguments with a fixed source representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Symplectic.Two Heisenberg Heisenberg.TensorIdentification

attribute [local instance] model_poly CompletedTensor.polynormable StarExact.full_smul

/-- Either of the two ambient arguments. The same representation and pairing
occur in every summand and in the open-cell integral. -/
inductive Doubling {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ E] [FirstCountableTopology E] [AddCommGroup F] [Module ℂ F]
    (dg : Measure G) (π : G →* (E →L[ℂ] E)) (M : Pairing E F)
    (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle) (a b : Signs × Bool → Three) : Prop
  | iso
    {K L D : Type} [Group K] [Group L] [Group D]
    [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K]
    {dk : Measure K}
    {i : K →* L} {j : G →* L} {ι : D →* L}
    {U : Cases s xs → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
    {σ : ∀ k, L → U k →L[ℂ] U k} {A : WeakAC.{0} D}
    [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
    {J : Type} [Fintype J] {W Z : J → Type} {Y : J → Type}
    [∀ r, AddCommGroup (W r)] [∀ r, Module ℂ (W r)] [∀ r, TopologicalSpace (W r)]
    [∀ r, AddCommGroup (Z r)] [∀ r, Module ℂ (Z r)] [∀ r, TopologicalSpace (Z r)]
    [∀ r, AddCommGroup (Y r)] [∀ r, Module ℂ (Y r)] [∀ r, TopologicalSpace (Y r)]
    {τ : ∀ r, L → W r →L[ℂ] W r} {ρ : ∀ r, L → Z r →L[ℂ] Z r}
    {Q : ∀ r, Pairing (W r) (Z r)} {t : ∀ r, D → Y r →L[ℂ] Y r}
    (T : Tests dg dk i j ι A (coefficients π M) σ q v a b)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hc : (Fintype.card J : ℤ) = doubleFactor s)
    (hQ : ∀ r, CompactSource dk i (τ r) (ρ r) (Q r))
    (hr : ∀ r, Presents dg (coefficients π M) (Q r) (τ r ∘ j) (τ r ∘ ι) (t r))
    (hy : ∀ r, A.has (t r) (InducedWeak s xs q v))
    (e : (∀ k, U k) ≃L[ℂ] (∀ r, W r))
    (he : ∀ g u, e (piAct σ g u) = piAct τ g (e u))
  | residual
    {K L D : Type} [Group K] [Group L] [Group D]
    [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K]
    {dk : Measure K}
    {i : K →* L} {j : G →* L} {ι : D →* L}
    {U : Cases s xs → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
    {σ : ∀ k, L → U k →L[ℂ] U k} {A : WeakAC.{0} D}
    [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
    {J : Type} [Fintype J] {H : J → Type} [∀ r, Group (H r)]
    [∀ r, TopologicalSpace (H r)] {l m n : J → ℕ}
    [TopologicalSpace L]
    {B : ∀ r, Oscillator (H r × G) (l r)} {C : ∀ r, Oscillator (D × H r) (m r)}
    {O : ∀ r, Oscillator (L × H r) (n r)}
    [MeasurableMul G] [dg.IsMulRightInvariant]
    {W Z : Type} {Y : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [FirstCountableTopology W] [PolynormableSpace ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y]
    [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y]
    {τ : L →* (W →L[ℂ] W)} {τ' : L → Z →L[ℂ] Z}
    {Q : Pairing W Z} {t' : D →* (Y →L[ℂ] Y)}
    {f : (∀ r, U r) →L[ℂ] W} {p : W →L[ℂ] (∀ r, Full (Symplectic.source (O r)))}
    [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D]
    [PolynormableSpace ℂ Y]
    {dD : Measure D} [SigmaFinite dD] {w : D → ℝ}
    {K' : Type} [Group K'] [TopologicalSpace K'] [MeasurableSpace K']
    [IsTopologicalGroup K'] [BorelSpace K'] [CompactSpace K'] [SecondCountableTopology K']
    {dk' : Measure K'} [IsFiniteMeasure dk'] [dk'.IsMulRightInvariant]
    [dk'.IsOpenPosMeasure] [dk'.IsInvInvariant]
    {i' : K' →* D} {Z' : Type} [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace Z']
    {ν : D → Z' →L[ℂ] Z'} {M' : Pairing Y Z'}
    {V R : Type} [Fintype R] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P : Paths V D R}
    (T : Tests dg dk i j ι A (coefficients π M) σ q v a b)
    (hC : s = .Cstar)
    (hs : ∀ r, ∃ X, Splits X (O r) (B r) (C r) j ι)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hQ : CompactSource dk i τ τ' Q)
    (hprincipal : Presents dg (coefficients π M) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hi' : Continuous i') (hc : CompactSource dk' i' t' ν M')
    (hm : Moderate w (piAct fun k ↦ (T k).out))
    (hcycle :
      ((∀ (S : Submodule ℂ Y), IsClosed (S : Set Y) →
        ∀ h : ∀ g y, y ∈ S → t' g y ∈ S, SchwartzGenerated dD w i' (restricted t' S h)) ∧
        A.Visible P i' (doubledOrbit s xs (q.1+q.2))) ∨
      ∃ Q₀ : OrbitRanks V (doubledOrbit s xs (q.1+q.2)), A.Filtered P i' Q₀)
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P i' xs.sum (full (C r) (full (B r) π)))
    (hy : A.has t' (InducedWeak s xs q v))

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ E] [FirstCountableTopology E] [AddCommGroup F] [Module ℂ F]
    {dg : Measure G} {π : G →* (E →L[ℂ] E)} {M : Pairing E F}
    {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle} {a b : Signs × Bool → Three}

theorem Doubling.equalities (d : Doubling dg π M s xs q v a b)
    (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    Equalities s xs q v a b := by
  cases d with
  | iso T hsep hc hQ hr hy e he =>
    exact T.theorem_10_2_abc h hv hsep hc hQ hr hy e he
  | residual T hC hs hsep hQ hprincipal hi hf hsurj ho hk hp hi' hc hm hcycle hl hy =>
    rcases hcycle with ⟨hg,hw⟩|⟨Q₀,hA⟩
    · exact T.theorem_10_2_d h hC hv hs hsep hQ hprincipal hi hf hsurj ho hk hp hi' hc hm hg hw hl hy
    · exact T.conclude h hv (T.total_d_graded h hC hs hsep hQ hprincipal hi hf hsurj ho hk hp
        hi' hc hA hl hy)

end InductionStep

end BMSZ.Analysis.SectionTen
