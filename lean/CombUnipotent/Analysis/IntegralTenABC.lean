import CombUnipotent.Analysis.IntegralTenTests

/-! # From the ambient isomorphism to (10.2) for parts (a) to (c) -/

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
  {F : Type*} [AddCommGroup F] [Module ℂ F] {α : G → Pairing E F}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {U : Cases s xs → Type}
  [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
  {σ : ∀ k, L → U k →L[ℂ] U k} {a b : Signs × Bool → Three} {A : WeakAC.{u} D}
variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  {J : Type} [Fintype J] {W Z : J → Type*} {Y : J → Type u}
  [∀ r, AddCommGroup (W r)] [∀ r, Module ℂ (W r)] [∀ r, TopologicalSpace (W r)]
  [∀ r, AddCommGroup (Z r)] [∀ r, Module ℂ (Z r)] [∀ r, TopologicalSpace (Z r)]
  [∀ r, AddCommGroup (Y r)] [∀ r, Module ℂ (Y r)] [∀ r, TopologicalSpace (Y r)]
  {τ : ∀ r, L → W r →L[ℂ] W r} {ρ : ∀ r, L → Z r →L[ℂ] Z r}
  {Q : ∀ r, Pairing (W r) (Z r)} {t : ∀ r, D → Y r →L[ℂ] Y r}

variable (T : Tests dg dk i j ι A α σ q v a b)

include T in
theorem Tests.total_abc
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hc : (Fintype.card J : ℤ) = doubleFactor s)
    (hQ : ∀ r, CompactSource dk i (τ r) (ρ r) (Q r))
    (hr : ∀ r, Presents dg α (Q r) (τ r ∘ j) (τ r ∘ ι) (t r))
    (hy : ∀ r, A.has (t r) (InducedWeak s xs q v))
    (e : (∀ k, U k) ≃L[ℂ] (∀ r, W r))
    (he : ∀ g u, e (piAct σ g u) = piAct τ g (e u)) :
    Total s xs q v b := by
  have hpr := CompactSource.sum hQ
  have ha := (CompactAverages.sum fun k ↦ (T k).ready).of_injection
    (f := e.toContinuousLinearMap) hpr e.injective he
  have ht := ha.compare (f := e.toContinuousLinearMap) hpr.toCompactPair hsep e.injective he
  exact WeakAC.lemma_10_6_abc hc (fun k ↦ (T k).cycle) hy
    ((Presents.sum fun k ↦ (T k).presents).equiv (Presents.sum hr) e ht
      (fun g ↦ he (j g)) (fun y ↦ he (ι y)))

include T in
theorem Tests.theorem_10_2_abc (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hc : (Fintype.card J : ℤ) = doubleFactor s)
    (hQ : ∀ r, CompactSource dk i (τ r) (ρ r) (Q r))
    (hr : ∀ r, Presents dg α (Q r) (τ r ∘ j) (τ r ∘ ι) (t r))
    (hy : ∀ r, A.has (t r) (InducedWeak s xs q v))
    (e : (∀ k, U k) ≃L[ℂ] (∀ r, W r))
    (he : ∀ g u, e (piAct σ g u) = piAct τ g (e u)) :
    Equalities s xs q v a b :=
  T.conclude h hv (T.total_abc hsep hc hQ hr hy e he)

end BMSZ.Analysis.SectionTen
