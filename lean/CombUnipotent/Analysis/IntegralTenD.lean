import CombUnipotent.Analysis.IntegralTenDExact

/-! # Proof of (10.2) with the quaternionic residual term -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

variable {K L G D : Type*} [Group K] [Group L] [Group G] [Group D]
  [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K] [MeasurableSpace G]
  {dk : Measure K} {dg : Measure G}
  {i : K →* L} {j : G →* L} {ι : D →* L}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {F : Type*} [AddCommGroup F] [Module ℂ F]
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {U : Cases s xs → Type}
  [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
  {σ : ∀ k, L → U k →L[ℂ] U k} {a b : Signs × Bool → Three} {A : WeakAC.{u} D}
variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

open Symplectic Symplectic.Two Heisenberg Heisenberg.TensorIdentification

attribute [local instance] model_poly CompletedTensor.polynormable StarExact.full_smul

variable {J : Type} [Fintype J] {H : J → Type*} [∀ r, Group (H r)]
  [∀ r, TopologicalSpace (H r)] {l m n : J → ℕ}
  [TopologicalSpace G] [TopologicalSpace L]
  {B : ∀ r, Oscillator (H r × G) (l r)} {C : ∀ r, Oscillator (D × H r) (m r)}
  {O : ∀ r, Oscillator (L × H r) (n r)}
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : G →* (E →L[ℂ] E)} {M : Pairing E F}
  [MeasurableMul G] [dg.IsMulRightInvariant]
  {W Z : Type*} {Y : Type u} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [FirstCountableTopology W] [PolynormableSpace ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y] [T2Space Y]
  [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y]
  {τ : L →* (W →L[ℂ] W)} {τ' : L → Z →L[ℂ] Z}
  {Q : Pairing W Z} {t' : D →* (Y →L[ℂ] Y)}
  {f : (∀ r, U r) →L[ℂ] W} {p : W →L[ℂ] (∀ r, Full (Symplectic.source (O r)))}

variable (T : Tests dg dk i j ι A (coefficients π M) σ q v a b)

universe v₁ v₂ v₃ v₄
variable [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D]
  [PolynormableSpace ℂ Y]
  {dD : Measure D} [SigmaFinite dD] {w : D → ℝ}
  {K' : Type*} [Group K'] [TopologicalSpace K'] [MeasurableSpace K']
  [IsTopologicalGroup K'] [BorelSpace K'] [CompactSpace K'] [SecondCountableTopology K']
  {dk' : Measure K'} [IsFiniteMeasure dk'] [dk'.IsMulRightInvariant]
  [dk'.IsOpenPosMeasure] [dk'.IsInvInvariant]
  {i' : K' →* D} {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace Z']
  {ν : D → Z' →L[ℂ] Z'} {M' : Pairing Y Z'}
  {V R : Type*} [Fintype R] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {P : Paths V D R}

theorem Tests.total_d (h : Setup s xs q) (hC : s = .Cstar)
    (hs : ∀ r, ∃ X, Splits X (O r) (B r) (C r) j ι)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hQ : CompactSource dk i τ τ' Q)
    (hprincipal : Presents dg (coefficients π M) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hi' : Continuous i') (hc : CompactSource dk' i' t' ν M')
    (hm : Moderate w (piAct fun k ↦ (T k).out))
    (hg : ∀ (S : Submodule ℂ Y), IsClosed (S : Set Y) →
      ∀ h : ∀ g y, y ∈ S → t' g y ∈ S, SchwartzGenerated dD w i' (restricted t' S h))
    (hw : A.Visible P i' (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ r, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i' xs.sum (full (C r) (full (B r) π)))
    (hy : A.has t' (InducedWeak s xs q v)) :
    Total s xs q v b := by
  have hclosed : ClosedImages (piAct fun k ↦ (T k).out) t' :=
    closed_images_of_moderate hi' hc (fun x ↦ continuous_pi fun k ↦ (T k).strong (x k)) hm hg
  exact WeakAC.lemma_10_6_d (dk := dk') h hC hi' hw hl (fun k ↦ (T k).cycle) hy
    (T.third hs hsep hQ hprincipal hi hf hsurj ho hk hp hclosed)

theorem Tests.theorem_10_2_d (h : Setup s xs q) (hC : s = .Cstar)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hs : ∀ r, ∃ X, Splits X (O r) (B r) (C r) j ι)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hQ : CompactSource dk i τ τ' Q)
    (hprincipal : Presents dg (coefficients π M) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hi' : Continuous i') (hc : CompactSource dk' i' t' ν M')
    (hm : Moderate w (piAct fun k ↦ (T k).out))
    (hg : ∀ (S : Submodule ℂ Y), IsClosed (S : Set Y) →
      ∀ h : ∀ g y, y ∈ S → t' g y ∈ S, SchwartzGenerated dD w i' (restricted t' S h))
    (hw : A.Visible P i' (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ r, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i' xs.sum (full (C r) (full (B r) π)))
    (hy : A.has t' (InducedWeak s xs q v)) :
    Equalities s xs q v a b :=
  T.conclude h hv (T.total_d h hC hs hsep hQ hprincipal hi hf hsurj ho hk hp hi' hc hm hg hw hl hy)

end BMSZ.Analysis.SectionTen
