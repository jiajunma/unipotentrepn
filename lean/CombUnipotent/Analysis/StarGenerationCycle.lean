import CombUnipotent.Analysis.IntegralTenD
import CombUnipotent.Analysis.StarGenerationExact

/-! # The residual cycle comparison using only the compact finite vectors -/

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

  {τ : L →* (W →L[ℂ] W)} {τ' : L → Z →L[ℂ] Z}
  {Q : Pairing W Z} {t' : D →* (Y →L[ℂ] Y)}
  {f : (∀ r, U r) →L[ℂ] W} {p : W →L[ℂ] (∀ r, Full (Symplectic.source (O r)))}

variable (T : Tests dg dk i j ι A (coefficients π M) σ q v a b)

universe v₁ v₂ v₃ v₄
variable [PolynormableSpace ℂ Y]
  {K' : Type*} [Group K'] [TopologicalSpace K'] [MeasurableSpace K']
  [IsTopologicalGroup K'] [BorelSpace K'] [CompactSpace K'] [SecondCountableTopology K']
  {dk' : Measure K'} [IsFiniteMeasure dk'] [dk'.IsMulRightInvariant]
  [dk'.IsOpenPosMeasure] [dk'.IsInvInvariant]
  {i' : K' →* D} {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace Z']
  {ν : D → Z' →L[ℂ] Z'} {M' : Pairing Y Z'}
  {V R : Type*} [Fintype R] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {P : Paths V D R}

include T in
theorem Tests.total_d_graded (h : Setup s xs q) (hC : s = .Cstar)
    (hs : ∀ r, ∃ X, Splits X (O r) (B r) (C r) j ι)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hQ : CompactSource dk i τ τ' Q)
    (hprincipal : Presents dg (coefficients π M) Q (τ ∘ j) (τ ∘ ι) t')
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct σ g u) = τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g w, p (τ g w) = fullBlock O g (p w))
    (hi' : Continuous i') (hc : CompactSource dk' i' t' ν M')
    {Q₀ : OrbitRanks V (doubledOrbit s xs (q.1+q.2))}
    (hA : A.Filtered P i' Q₀)
    (hl : ∀ r, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i' xs.sum (full (C r) (full (B r) π)))
    (hy : A.has t' (InducedWeak s xs q v)) :
    Total s xs q v b := by
  have cmp := (CompactAverages.sum fun k ↦ (T k).ready).of_injection hQ hi hf
  have hm := cmp.compare hQ.toCompactPair hsep hi hf
  have ha (g h : G) (x : E) (y : F) :
      coefficients π M g (π h x) y = coefficients π M (g*h) x y := by
    change M (π g (π h x)) y = M (π (g*h) x) y
    rw [map_mul]
    rfl
  have hb (g h : G) (w : W) : (τ ∘ j) g ((τ ∘ j) h w) = (τ ∘ j) (g*h) w := by
    simp only [Function.comp_apply,map_mul]
    rfl
  have hcont : Continuous fun k ↦ (i' k)⁻¹ := by
    simpa only [Function.comp_def,map_inv] using hi'.comp continuous_inv
  have htests := WeakAC.test_sum fun k ↦ (T k).cycle
  have hac : Accepts dk' (fun k ↦ (i' k)⁻¹) (piAct fun k ↦ (T k).out)
      {κ | Continuous κ} :=
    accepts_compact fun x ↦ continuous_pi fun k ↦ ((T k).strong (x k)).comp hcont
  obtain ⟨_,_,_,_,hcycle,hq⟩ :=
    (Presents.sum fun k ↦ (T k).presents).exact_closure (ρ := fullBlock O ∘ j)
      (τ := fullBlock O ∘ ι) hprincipal hm
      (fun g ↦ hf (j g)) (fun k ↦ hf (ι k)) hsurj ho hk
      (fun g ↦ hp (j g)) (fun k ↦ hp (ι k)) ha hb (block_commutes hs) hc hac hA htests hy
  obtain ⟨e,he⟩ := smaller_full π hs
  have hh : doubleFactor s = 1 := by rw [hC]; rfl
  unfold Total
  rw [hh,one_smul]
  exact WeakAC.exact (dk := dk') h hC (WeakAC.Graded.visible hA.graded) hl
    (fun j ↦ Two.smaller_strong π (B j) (C j) hcont)
    (fun j ↦ Two.smaller_accepts π (B j) (C j) hcont)
    (fun j ↦ Two.smaller_dual π (B j) (C j))
    hcycle hy (hq.change e he)

end BMSZ.Analysis.SectionTen
