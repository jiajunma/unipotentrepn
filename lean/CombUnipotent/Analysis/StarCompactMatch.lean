import CombUnipotent.Analysis.StarExactIrreducible
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # Restrictions of compact averages to an admissible subrepresentation -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}

/-- The tests need to agree only on the subrepresentation. -/
def Match (f : U →L[ℂ] W) (B : Pairing U V) (C : Pairing W Z) (v : V) (z : Z) :=
  ∀ x, B x v = C (f x) z

/-- The matched tests on each side determine every continuous linear form. -/
structure Exhausts (f : U →L[ℂ] W) (B : Pairing U V) (C : Pairing W Z) : Prop where
  first : ∀ L : V →L[ℂ] ℂ, (∀ v z, Match f B C v z → L v = 0) → ∀ v, L v = 0
  last : ∀ L : Z →L[ℂ] ℂ, (∀ v z, Match f B C v z → L z = 0) → ∀ z, L z = 0

variable {H K : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V}
  {τ : H → W →L[ℂ] W} {ρ : H → Z →L[ℂ] Z}
  {i : K → H} {dk : Measure K}
  (b : QuotientDual.Paired π σ B) (c : QuotientDual.Paired τ ρ C)
  (he : ∀ h x, f (π h x) = τ h (f x))
  (ha : Admissible dk i π)
  (hv : Accepts dk i σ {κ | Continuous κ})
  (hz : Accepts dk i ρ {κ | Continuous κ})

def weak (dk : Measure K) (i : K → H) (σ : H → V →L[ℂ] V) (κ : K → ℂ) (v a : V) :=
  ∀ L : V →L[ℂ] ℂ, L a = ∫ k, κ k * L (σ (i k) v) ∂dk

include b c he
omit [Group K] [TopologicalSpace K] in
theorem match_integrals {κ : K → ℂ} {v v' : V} {z z' : Z} (S : Submodule ℂ U)
    (hS : ∀ x, ∃ y ∈ S, ∀ L : U →L[ℂ] ℂ, L y = ∫ k, κ k * L (π (i k)⁻¹ x) ∂dk)
    (h₁ : weak dk i σ κ v v') (h₂ : weak dk i ρ κ z z')
    (h : ∀ x ∈ S, B x v = C (f x) z) :
    Match f B C v' z' := by
  intro x
  obtain ⟨y,hy,ht⟩ := hS x
  let L : V →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M : Z →L[ℂ] ℂ := ⟨C (f x),c.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let P : U →L[ℂ] ℂ := ⟨B.flip v,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Q : U →L[ℂ] ℂ := ⟨(C.flip z).comp f.toLinearMap,
    c.continuous.comp (f.continuous.prodMk continuous_const)⟩
  change L v' = M z'
  rw [h₁,h₂]
  change (∫ k, κ k * B x (σ (i k) v) ∂dk) = ∫ k, κ k * C (f x) (ρ (i k) z) ∂dk
  simp_rw [b.adjoint,c.adjoint,← he]
  exact (ht P).symm.trans ((h y hy).trans (ht Q))

include ha hv hz
theorem match_left (hf : Function.Injective f) {κ : K → ℂ}
    (hk : Continuous κ) (hκ : FiniteKernel κ) (v : V) :
    ∃ v' z', Match f B C v' z' ∧ weak dk i σ κ v v' := by
  obtain ⟨S,hS,hs⟩ := ha _ hk hκ
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨z,hz₀⟩ := c.interpolate (S.map f.toLinearMap) ((B.flip v).comp p)
  obtain ⟨v',hv'⟩ := hv _ hk v
  obtain ⟨z',hz'⟩ := hz _ hk z
  refine ⟨v',z',match_integrals b c he S hs hv' hz' ?_,hv'⟩
  intro x hx
  have hp' : p (f x) = x := DFunLike.congr_fun hp x
  rw [hz₀ (f x) ⟨x,hx,rfl⟩,LinearMap.comp_apply,hp']
  rfl

theorem match_right {κ : K → ℂ} (hk : Continuous κ) (hκ : FiniteKernel κ) (z : Z) :
    ∃ v' z', Match f B C v' z' ∧ weak dk i ρ κ z z' := by
  obtain ⟨S,hS,hs⟩ := ha _ hk hκ
  obtain ⟨v,h⟩ := b.interpolate S ((C.flip z).comp f.toLinearMap)
  obtain ⟨v',hv'⟩ := hv _ hk v
  obtain ⟨z',hz'⟩ := hz _ hk z
  exact ⟨v',z',match_integrals b c he S hs hv' hz' h,hz'⟩


variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem exhausts (hf : Function.Injective f)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hσ : ∀ v, Continuous fun k ↦ σ (i k) v) (hρ : ∀ z, Continuous fun k ↦ ρ (i k) z)
    (hs : ∀ v, σ (i 1) v = v) (hr : ∀ z, ρ (i 1) z = z) :
    Exhausts f B C := by
  constructor
  · intro L hx v
    have h (κ : K → ℂ) (hk : Continuous κ) (hκ : FiniteKernel κ) :
        (∫ k, κ k * L (σ (i k) v) ∂dk) = 0 := by
      obtain ⟨v',z',hm,he⟩ := match_left b c he ha hv hz hf hk hκ v
      exact (he L).symm.trans (hx v' z' hm)
    have hd := OpenCell.Kernels.detect hsep (L.continuous.comp (hσ v)) h 1
    simpa only [Function.comp_apply,hs] using hd
  · intro L hx z
    have h (κ : K → ℂ) (hk : Continuous κ) (hκ : FiniteKernel κ) :
        (∫ k, κ k * L (ρ (i k) z) ∂dk) = 0 := by
      obtain ⟨v',z',hm,he⟩ := match_right b c he ha hv hz hk hκ z
      exact (he L).symm.trans (hx v' z' hm)
    have hd := OpenCell.Kernels.detect hsep (L.continuous.comp (hρ z)) h 1
    simpa only [Function.comp_apply,hr] using hd

end BMSZ.Analysis.StarExact
