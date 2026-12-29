import CombUnipotent.Annihilator.WeightPairing

/-! # Spanning the Cartan by coroots and the centre -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)

theorem center_subset_cartan (B : Flag D) (x : D.L) (hx : x ∈ center ℂ D.L) : x ∈ B.h := by
  rw [← B.cartan.self_normalizing]
  apply (B.h.mem_normalizer_iff' _).mpr
  intro y _
  rw [(mem_maxTrivSubmodule ℂ D.L D.L x).mp hx y]
  exact B.h.zero_mem

theorem center_of_vanishing (H : B.h) (h : ∀ a : R.positive, a.val H = 0) :
    H.val ∈ center ℂ D.L := by
  apply (mem_maxTrivSubmodule ℂ D.L D.L H.val).mpr
  suffices he : ⊤ ≤ (ad ℂ D.L H.val).ker by
    intro y
    rw [← lie_skew,show ⁅H.val,y⁆ = 0 from he (Submodule.mem_top (x := y)),neg_zero]
  rw [← R.triangular_span]
  apply sup_le
  · let p := (ad ℂ D.L H.val).comp B.b.incl.toLinearMap
    have hp : p.ker = ⊤ := by
      apply R.borel_span
      · exact B.cartan_commutes H
      intro a y hy
      change ⁅H.val,y.val⁆ = 0
      rw [hy.2 H,h a,zero_smul]
    exact fun y hy ↦ LinearMap.mem_ker.mp (show (⟨y,hy⟩ : B.b) ∈ p.ker from hp.ge Submodule.mem_top)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change ⁅H.val,R.negative a⁆ = 0
  rw [(R.negative_root a).2 H,LinearMap.neg_apply,h a,neg_zero,zero_smul]

theorem dual_zero (μ : B.Weight) (hz : ∀ H : B.h, H.val ∈ center ℂ D.L → μ H = 0)
    (ha : ∀ a : R.positive, μ (R.coroot a.val) = 0) : μ = 0 := by
  obtain ⟨K⟩ := D.invariant_form B.reductive
  have hx : (R.dualElement K μ).val ∈ center ℂ D.L := by
    apply R.center_of_vanishing
    intro a
    obtain ⟨c,hc⟩ := R.coroot_form K a
    have hn : c ≠ 0 := by
      intro e
      have he := hc a.val
      rw [R.pair _ a.prop,e,zero_mul] at he
      norm_num at he
    exact (mul_eq_zero.mp ((hc μ).symm.trans (ha a))).resolve_left hn
  have he : (R.dualElement K μ).val = 0 := by
    apply K.central _ hx
    intro z h
    let H : B.h := ⟨z,center_subset_cartan B z h⟩
    exact (R.dualElement_apply K μ H).trans (hz H h)
  ext H
  rw [← R.dualElement_apply K μ,he,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

theorem dual_coroot_multiple (a : R.positive) :
    ∃ c : ℂ, R.coroot a.val = c • R.dualElement K a.val := by
  obtain ⟨c,hc⟩ := R.coroot_form K a
  refine ⟨c,?_⟩
  apply (Module.evalEquiv ℂ B.h).injective
  apply LinearMap.ext
  intro μ
  change μ (R.coroot a.val) = μ (c • R.dualElement K a.val)
  rw [map_smul,smul_eq_mul,hc,R.dualElement_symm]

theorem coroot_span :
    Submodule.span ℂ ({H : B.h | H.val ∈ center ℂ D.L} ∪
      Set.range (fun a : R.positive ↦ R.coroot a.val)) = ⊤ := by
  apply top_unique
  intro H _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  have he := R.dual_zero f
    (fun x hx ↦ hf x (Submodule.subset_span (Or.inl hx)))
    (fun a ↦ hf _ (Submodule.subset_span (Or.inr ⟨a,rfl⟩)))
  rw [he,LinearMap.zero_apply]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
