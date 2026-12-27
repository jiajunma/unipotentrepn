import CombUnipotent.Analysis.CartanOrthogonalTrace

/-! # Orthogonalizing a finite family in prescribed weight spaces -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie.Gram

open Finset

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

def others (v : ι → W) (i : ι) := Submodule.span ℝ (v '' (↑(univ.erase i) : Set ι))

theorem replace {v : ι → W} (hv : LinearIndependent ℝ v) {i : ι} {w : W}
    (hw : w ∉ others v i) : LinearIndependent ℝ (Function.update v i w) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [← add_sum_erase _ _ (mem_univ i),Function.update_self] at hg
  have he : (∑ j ∈ univ.erase i, g j • Function.update v i w j) =
      ∑ j ∈ univ.erase i, g j • v j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he] at hg
  have h₀ : g i = 0 := by
    by_contra hn
    apply hw
    apply ((others v i).smul_mem_iff hn).mp
    rw [eq_neg_of_add_eq_zero_left hg]
    apply Submodule.neg_mem
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,hj,rfl⟩)
  apply Fintype.linearIndependent_iff.mp hv g
  rw [← add_sum_erase _ _ (mem_univ i),h₀,zero_smul]
  rwa [h₀,zero_smul] at hg


variable {B : LinearMap.BilinForm ℝ W} {U : ι → Submodule ℝ W}

theorem step {v : ι → W} {s : Finset ι} {i : ι} (hi : i ∉ s)
    (hp : ∀ i, ∀ x ∈ U i, x ≠ 0 → 0 < B x x)
    (ht : ∀ i j, ∀ x ∈ U i, ∀ y ∈ U j, (B y x) • y ∈ U i)
    (hv : LinearIndependent ℝ v) (hm : ∀ i, v i ∈ U i)
    (hn : ∀ j ∈ s, ∀ k ∈ s, B (v j) (v k) = if j = k then 1 else 0) :
    ∃ w ∈ U i, w ∉ others v i ∧ B w w = 1 ∧ ∀ j ∈ s, B (v j) w = 0 := by
  let p := ∑ j ∈ s, B (v j) (v i) • v j
  let x := v i - p
  have hx : x ∈ U i := (U i).sub_mem (hm i) (Submodule.sum_mem _ fun j _ ↦ ht i j _ (hm i) _ (hm j))
  have hn' : x ∉ others v i := by
    intro h
    have h₀ : v i ∉ others v i := hv.notMem_span_image (by simp)
    apply h₀
    rw [show v i = x + p from (sub_add_cancel ..).symm]
    apply (others v i).add_mem h
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j,mem_erase.mpr ⟨fun e ↦ hi (e ▸ hj),mem_univ j⟩,rfl⟩)
  have hxx := hp i x hx fun h ↦ hn' (h.symm ▸ (others v i).zero_mem)
  have hs := Real.sqrt_pos.mpr hxx
  refine ⟨(Real.sqrt (B x x))⁻¹ • x,(U i).smul_mem _ hx,
    fun h ↦ hn' (((others v i).smul_mem_iff (inv_ne_zero hs.ne')).mp h),?_,?_⟩
  · rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hxx.le,inv_mul_cancel₀ hxx.ne']
  intro j hj
  have he : B (v j) p = B (v j) (v i) := by
    unfold p
    rw [map_sum,sum_eq_single_of_mem j hj]
    · rw [map_smul,hn j hj j hj,ite_eq_left rfl,smul_eq_mul,mul_one]
    intro k hk hkj
    rw [map_smul,hn j hj k hk,ite_eq_right hkj.symm,smul_zero]
  unfold x
  rw [map_smul,map_sub (B (v j)),he,sub_self,smul_zero]

theorem adapt (B : LinearMap.BilinForm ℝ W) (U : ι → Submodule ℝ W)
    (hs : ∀ x y, B x y = B y x)
    (hp : ∀ i, ∀ x ∈ U i, x ≠ 0 → 0 < B x x)
    (ht : ∀ i j, ∀ x ∈ U i, ∀ y ∈ U j, B y x • y ∈ U i)
    (v : ι → W) (hv : LinearIndependent ℝ v) (hm : ∀ i, v i ∈ U i)
    (s : Finset ι) :
    ∃ w : ι → W, LinearIndependent ℝ w ∧ (∀ i, w i ∈ U i) ∧
      ∀ j ∈ s, ∀ k ∈ s, B (w j) (w k) = if j = k then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,hm,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,hm',hn⟩ := ih
    obtain ⟨w,hw,h',hh,he⟩ := step hi hp ht hu hm' hn
    refine ⟨Function.update u i w,replace hu h',?_,?_⟩
    · intro j
      by_cases hj : j = i
      · rwa [hj,Function.update_self]
      rw [Function.update_of_ne hj]
      exact hm' j
    intro j hj k hk
    have d (a) (ha : a ∈ s) : a ≠ i := fun e ↦ hi (e ▸ ha)
    rcases mem_insert.mp hj with rfl|hj₂ <;> rcases mem_insert.mp hk with rfl|hk₂
    · rw [Function.update_self,hh,ite_eq_left rfl]
    · rw [Function.update_self,Function.update_of_ne (d _ hk₂),hs,he _ hk₂,ite_eq_right (d _ hk₂).symm]
    · rw [Function.update_self,Function.update_of_ne (d _ hj₂),he _ hj₂,ite_eq_right (d _ hj₂)]
    · rw [Function.update_of_ne (d _ hj₂),Function.update_of_ne (d _ hk₂),hn _ hj₂ _ hk₂]

end BMSZ.Analysis.Polar.Lie.Gram
