import CombUnipotent.Analysis.QuotientDualGraph
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-! # Comparison of two dual realizations of a smooth representation

Only the canonical contragredient pairing is assumed to have smoothing.
Dixmier–Malliavin factorization on the second variables supplies a comparison
map and proves its density. Closed image of intertwiners is a separate input.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Filter Topology MeasureTheory

variable {H V U W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : H → V →L[ℂ] V} {σ : H → U →L[ℂ] U} {ρ : H → W →L[ℂ] W}
  {B : Pairing V U} {C : Pairing V W}

/-- Invariance and separation for the two sides of a continuous bilinear form. -/
structure Paired (π : H → V →L[ℂ] V) (σ : H → U →L[ℂ] U) (B : Pairing V U) : Prop where
  continuous : Continuous (fun z : V × U ↦ B z.1 z.2)
  left : ∀ x, (∀ u, B x u = 0) → x = 0
  right : ∀ u, (∀ x, B x u = 0) → u = 0
  adjoint : ∀ g x u, B x (σ g u) = B (π g⁻¹ x) u

namespace Paired

theorem ext (b : Paired π σ B) {u v : U} (h : ∀ x, B x u = B x v) : u = v := by
  apply sub_eq_zero.mp
  apply b.right
  intro x
  rw [map_sub,h,sub_self]

omit [TopologicalSpace W] in
theorem injective (b : Paired π σ B) (j : U →ₗ[ℂ] W)
    (hj : ∀ x u, C x (j u) = B x u) : Function.Injective j := by
  intro u v h
  apply b.ext
  intro x
  rw [← hj,h, hj]

theorem equivariant (b : Paired π σ B) (c : Paired π ρ C)
    (j : U →ₗ[ℂ] W) (hj : ∀ x u, C x (j u) = B x u) (g u) :
    j (σ g u) = ρ g (j u) := by
  apply c.ext
  intro x
  rw [hj,c.adjoint,hj,b.adjoint]

variable [MeasurableSpace H] {μ : Measure H} {test : Set (H → ℂ)}

theorem compare (b : Paired π σ B) (c : Paired π ρ C)
    (hdm : OpenCell.Factorization μ test (fun g ↦ σ g))
    (hs : OpenCell.Smoothing μ test (fun g ↦ π g) C.flip) :
    ∃ j : U →ₗ[ℂ] W, ∀ x u, C x (j u) = B x u := by
  have rep (u : U) : ∃ w, ∀ x, C x w = B x u := by
    obtain ⟨n,f,v,hf,hu⟩ := hdm u
    let L (i : Fin n) : V →L[ℂ] ℂ :=
      ⟨B.flip (v i),b.continuous.comp (continuous_id.prodMk continuous_const)⟩
    choose w hw using fun i ↦ hs (f i) (hf i) (L i)
    refine ⟨∑ i,w i,fun x ↦ ?_⟩
    let J : U →L[ℂ] ℂ := ⟨B x,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
    change C x (∑ i,w i) = J u
    rw [map_sum,hu]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change C.flip (w i) x = ∫ g, f i g * B x (σ g (v i)) ∂μ
    simp_rw [b.adjoint]
    exact hw i x
  choose j hj using rep
  refine ⟨⟨⟨j,?_⟩,?_⟩,fun x u ↦ hj u x⟩
  · intro u v
    apply c.ext
    intro x
    simp only [map_add,hj]
  · intro a u
    change j (a • u) = a • j u
    apply c.ext
    intro x
    simp only [map_smul,hj]

theorem dense [Module ℝ W] [IsScalarTower ℝ ℂ W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W]
    (b : Paired π σ B) (c : Paired π ρ C)
    (hdm : OpenCell.Factorization μ test (fun g ↦ ρ g⁻¹))
    (hs : OpenCell.Smoothing μ test (fun g ↦ ρ g) C)
    (j : U →ₗ[ℂ] W) (hj : ∀ x u, C x (j u) = B x u) : DenseRange j := by
  intro w
  by_contra hn
  let S := (LinearMap.range j).topologicalClosure
  obtain ⟨L,r,hl,hw⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex (LinearMap.range j).isClosed_topologicalClosure
    (show w ∉ S from hn)
  have hz (u) : L (j u) = 0 := by
    by_contra h
    have hm : j u ∈ S := (LinearMap.range j).le_topologicalClosure ⟨u,rfl⟩
    have he := hl _ (S.smul_mem ((r : ℂ) / L (j u)) hm)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at he
    simp at he
  obtain ⟨n,f,v,hf,he⟩ := hdm w
  have hzero : L w = 0 := by
    rw [he]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨x,hx⟩ := hs _ (hf i) L
    have hx0 : x = 0 := by
      apply b.left
      intro u
      rw [← hj,hx]
      simp_rw [← b.equivariant c j hj,hz,mul_zero,integral_zero]
    rw [← hx,hx0,map_zero,LinearMap.zero_apply]
  have he₀ := hl _ S.zero_mem
  rw [hzero] at hw
  rw [map_zero] at he₀
  exact lt_asymm he₀ hw

end Paired
end BMSZ.Analysis.QuotientDual
