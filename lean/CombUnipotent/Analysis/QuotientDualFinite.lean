import CombUnipotent.Analysis.QuotientDualCW
import CombUnipotent.Analysis.OpenCellFrechetConvolution
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite-dimensional interpolation and the Schwartz generation criterion -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory OpenCell.Frechet

variable {H V U W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : H → V →L[ℂ] V} {σ : H → U →L[ℂ] U} {ρ : H → W →L[ℂ] W}
  {B : Pairing V U} {C : Pairing V W}

/-- If the right variables separate V, every functional on a finite subspace
of V is the restriction of pairing with some right variable. -/
theorem Paired.interpolate (b : Paired π σ B) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] (L : V →ₗ[ℂ] ℂ) : ∃ u, ∀ x ∈ S, B x u = L x := by
  let R : U →ₗ[ℂ] Module.Dual ℂ S := (B.comp S.subtype).flip
  have h : L.comp S.subtype ∈ LinearMap.range R := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective φ
    have hx : (x : V) = 0 := b.left x (fun u ↦
      ((LinearMap.range R).mem_dualAnnihilator _).mp hφ (R u) ⟨u,rfl⟩)
    change L x = 0
    rw [hx,map_zero]
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun x hx ↦ DFunLike.congr_fun hu ⟨x,hx⟩⟩

section
variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K → H}

/-- Finite-dimensional span of right translates, for the compact kernels. -/
def FiniteKernel (f : K → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : K ↦ fun k ↦ f (k*a)))

/-- The finite rank consequence of admissibility, stated for compact convolution. -/
def Admissible (dk : Measure K) (i : K → H) (π : H → V →L[ℂ] V) : Prop :=
  ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
    ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
      ∀ x, ∃ y ∈ S, ∀ L : V →L[ℂ] ℂ, L y = ∫ k, κ k * L (π (i k)⁻¹ x) ∂dk

/-- Existence of weak averages for the given class of scalar kernels. -/
def Accepts (dk : Measure K) (i : K → H) (σ : H → U →L[ℂ] U) (test : Set (K → ℂ)) : Prop :=
  ∀ κ ∈ test, ∀ u, ∃ v, ∀ L : U →L[ℂ] ℂ, L v = ∫ k, κ k * L (σ (i k) u) ∂dk

def Reproduced (dk : Measure K) (i : K → H) (σ : H → U →L[ℂ] U) (u : U) : Prop :=
  ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
    ∀ L : U →L[ℂ] ℂ, L u = ∫ k, κ k * L (σ (i k) u) ∂dk

theorem Paired.match_seed (b : Paired π σ B) (c : Paired π ρ C)
    (ha : Admissible dk i π) (hc : Accepts dk i σ {κ | Continuous κ})
    (w : W) (hw : Reproduced dk i ρ w) : ∃ u, ∀ x, B x u = C x w := by
  obtain ⟨κ,hκ,hf,h⟩ := hw
  obtain ⟨S,hS,hs⟩ := ha κ hκ hf
  obtain ⟨u,hu⟩ := b.interpolate S (C.flip w)
  obtain ⟨v,hv⟩ := hc κ hκ u
  refine ⟨v,fun x ↦ ?_⟩
  obtain ⟨y,hy,he⟩ := hs x
  let L : U →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M : W →L[ℂ] ℂ := ⟨C x,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let P : V →L[ℂ] ℂ := ⟨B.flip u,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Q : V →L[ℂ] ℂ := ⟨C.flip w,c.continuous.comp (continuous_id.prodMk continuous_const)⟩
  change L v = M w
  rw [hv,h]
  change (∫ k, κ k * B x (σ (i k) u) ∂dk) = ∫ k, κ k * C x (ρ (i k) w) ∂dk
  simp_rw [b.adjoint,c.adjoint]
  exact (he P).symm.trans ((hu y hy).trans (he Q))

variable [MeasurableSpace H] {dg : Measure H} {test : Set (H → ℂ)}

/-- Every vector is a sum of convolutions of specified generating vectors. -/
def Generated (dg : Measure H) (test : Set (H → ℂ)) (σ : H → U →L[ℂ] U)
    (seed : U → Prop) : Prop :=
  ∀ u, ∃ (n : ℕ) (f : Fin n → H → ℂ) (v : Fin n → U),
    (∀ a, f a ∈ test) ∧ (∀ a, seed (v a)) ∧ ∀ L : U →L[ℂ] ℂ,
      L u = ∑ a, ∫ g, f a g * L (σ g (v a)) ∂dg

omit [Group K] [TopologicalSpace K] [MeasurableSpace K] in
theorem Paired.match_generated (b : Paired π σ B) (c : Paired π ρ C)
    (hc : Accepts dg id σ test) {seed : W → Prop} (hg : Generated dg test ρ seed)
    (hm : ∀ w, seed w → ∃ u, ∀ x, B x u = C x w) (w : W) : ∃ u, ∀ x, B x u = C x w := by
  obtain ⟨n,f,v,hf,hs,hv⟩ := hg w
  choose u hu using fun a ↦ hm (v a) (hs a)
  choose z hz using fun a ↦ hc _ (hf a) (u a)
  refine ⟨∑ a,z a,fun x ↦ ?_⟩
  let L : U →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M : W →L[ℂ] ℂ := ⟨C x,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
  change L (∑ a,z a) = M w
  rw [map_sum,hv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hz]
  change (∫ g, f a g * B x (σ g (u a)) ∂dg) = ∫ g, f a g * C x (ρ g (v a)) ∂dg
  simp_rw [b.adjoint,c.adjoint,hu]

end
end BMSZ.Analysis.QuotientDual
