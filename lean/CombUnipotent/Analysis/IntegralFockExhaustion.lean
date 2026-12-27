import CombUnipotent.Analysis.IntegralFockConvolve
import CombUnipotent.Analysis.IntegralFockBaire

/-! # From a dense filtration supported on the null cone to analytic admissibility -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V K Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [Group K] {S : Submodule ℂ (K → ℂ)} {F : Layers V Y} {a : K → Module.End ℂ Y}
open QuotientDual MeasureTheory StarExact

variable {H : Type*} [Group H] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {i : K →* H} {t : H →* (Y →L[ℂ] Y)}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]

variable [dk.IsInvInvariant] [FirstCountableTopology Y] [BaireSpace Y] [dk.IsOpenPosMeasure]
  (hc : ∀ y, Continuous fun k ↦ t (i k) y)
  (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
  (hF : ∀ n, FiniteDimensional ℂ (F.space n))
  (hs : ∀ k n x, x ∈ F.space n → restrict i t k x ∈ F.space n)
  (hd : Dense (Fock.alg F : Set Y))
  {G : Type*} [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
  {s : Cover G Q} {τ : K → G} {xs : DualPart} {m : ℕ}
  (hj : ∀ k ∈ Q.compactGroup, ∃ g, s.rep (τ g) = k)
  (ht : ∀ k (p : Poly V) x, moved hs k (p • x) = translates s p (τ k) • moved hs k x)
  [IsNoetherian (Poly V) F.Gr] (hm : power F.Gr (Polarized.output Q xs) m = ⊥)

omit [dk.IsOpenPosMeasure] in
include hc ha hF hs hd hj ht hm in
theorem analytic : Admissible dk i t := by
  intro κ hκ hf
  obtain ⟨S,hS,hκS,he,hv⟩ := kernels hκ hf
  have := finite_copies hj hv ht hm
  obtain ⟨N,hN⟩ := cutoff hs (S := S)
  have hc' (x) : Continuous fun k ↦ t (i k)⁻¹ x := by
    simpa only [Function.comp_def,map_inv] using (hc x).comp continuous_inv
  refine ⟨F.space N,hF N,fun y ↦ ?_⟩
  obtain ⟨u,hu⟩ := ha κ hκ y
  refine ⟨u,test_mem _ _ ?_,hu⟩
  intro L hL
  obtain ⟨T,_,hT⟩ := Decay.finite_functional (dk := dk) hc L (hκ.comp continuous_inv)
    (inverse_kernel hf)
  have hw (x) : T x = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
    rw [hT]
    simpa only [Function.comp_apply,map_inv,inv_inv] using
      (integral_inv_eq_self (fun k ↦ κ k * L (t (i k)⁻¹ x)) dk)
  rw [hu,← hw]
  apply closure_minimal _ (isClosed_eq T.continuous continuous_const) (hd y)
  intro x hx
  obtain ⟨n,hn⟩ := Fock.mem_alg.mp hx
  obtain ⟨R,hR⟩ := convolutions he hc' ha x
  have hh (f) : R.val f ∈ F.space n := by
    apply test_mem
    intro A hA
    have hz (k) : A (t (i k)⁻¹ x) = 0 := by
      rw [← map_inv]
      exact hA _ (hs _ n _ hn)
    rw [hR]
    simp only [hz,mul_zero,integral_zero]
  change T x = 0
  rw [hw]
  exact (hR ⟨κ,hκS⟩ L).symm.trans (hL _ (hN R ⟨n,hh⟩ _))

include hc ha hF hs hd hj ht hm dk in
theorem countable : CountableTypes i t := by
  have h := analytic hc ha hF hs hd hj ht hm
  have h₁ (k) (x : Y) (hx : x ∈ Fock.alg F) : t (i k) x ∈ Fock.alg F := by
    obtain ⟨n,hn⟩ := Fock.mem_alg.mp hx
    exact Fock.mem_alg.mpr ⟨n,hs _ n _ hn⟩
  have h₂ (x : Y) (hx : x ∈ Fock.alg F) : FiniteOrbit i t x := by
    obtain ⟨n,hn⟩ := Fock.mem_alg.mp hx
    apply Submodule.finiteDimensional_of_le (S₂ := F.space n)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hs k _ _ hn
  exact ⟨F.space,hF,fun _ hy ↦ Fock.mem_alg.mp
    (Fock.finite_mem_of_dense hc h hd h₁ h₂ hy)⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
