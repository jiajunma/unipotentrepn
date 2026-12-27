import CombUnipotent.Analysis.CartanLieVectors

/-!
# Real independent vectors even in repeated restricted weight spaces

One can replace a single column by its real or imaginary part without
lowering the rank. The conjugation preserves the restriction of its weight.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Finset Complex

section Replace

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℂ W]

def others (v : ι → W) (i : ι) := Submodule.span ℂ (v '' (↑(univ.erase i) : Set ι))

theorem replace {v : ι → W} (hv : LinearIndependent ℂ v) {i : ι} {w : W}
    (hw : w ∉ others v i) : LinearIndependent ℂ (Function.update v i w) := by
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

end Replace

theorem real_choice (S : Submodule ℂ (Module.End ℂ V)) (ha : A ∈ C.g)
    (he : Acts H χ A) (h : A ∉ S) :
    ∃ X ∉ S, X ∈ real C ∧ Acts H χ X := by
  let X := A + C.sigma A
  let Y := I • (A - C.sigma A)
  by_cases hx : X ∈ S
  · have hy : Y ∉ S := by
      intro h'
      have h₁ := (S.smul_mem_iff I_ne_zero).mp h'
      apply h
      apply (S.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
      convert S.add_mem hx h₁ using 1
      rw [two_smul]
      unfold X
      abel
    refine ⟨Y,hy,⟨C.g.smul_mem _ (C.g.sub_mem ha (C.sigma_mem_g ha)),?_⟩,?_⟩
    · apply (C.sigma_eq_iff _).mp
      unfold Y
      rw [C.sigma_smul,sigma_sub,C.sigma_sq,conj_I,neg_smul,← smul_neg,neg_sub]
    · unfold Y
      rw [sub_eq_add_neg,← neg_one_smul ℂ (C.sigma A)]
      exact (he.add (he.sigma.smul _)).smul _
  · refine ⟨X,hx,⟨C.g.add_mem ha (C.sigma_mem_g ha),?_⟩,he.add he.sigma⟩
    apply (C.sigma_eq_iff _).mp
    unfold X
    rw [sigma_add,C.sigma_sq,add_comm]

variable [FiniteDimensional ℂ V]

theorem real_vectors (H : Seed C R) (hC : Matched C R) (s : Finset R.Positive) :
    ∃ v : R.Positive → Module.End ℂ V, LinearIndependent ℂ v ∧
      (∀ i, v i ∈ C.g ∧ Acts H (fun t ↦ R.rootVal t i) (v i)) ∧
      ∀ i ∈ s, C.IsReal (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨raw H,raw_independent H hC,fun i ↦ ⟨raw_mem H i,raw_acts H i⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,h,r⟩ := ih
    have hn : v i ∉ others v i := hv.notMem_span_image (by simp)
    obtain ⟨w,hw,hg,he⟩ := real_choice _ (h i).1 (h i).2 hn
    refine ⟨Function.update v i w,replace hv hw,?_,?_⟩
    · intro j
      by_cases hij : j = i
      · rw [hij,Function.update_self]
        exact ⟨hg.1,he⟩
      rw [Function.update_of_ne hij]
      exact h j
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · rw [Function.update_self]
      exact hg.2
    rw [Function.update_of_ne (show j ≠ i from fun he ↦ hi (he ▸ h'))]
    exact r _ h'

def positive (H : Seed C R) (hC : Matched C R) : Positive H := by
  let v := (real_vectors H hC univ).choose
  have hv := (real_vectors H hC univ).choose_spec
  exact ⟨v,fun i ↦ ⟨(hv.2.1 i).1,hv.2.2 i (mem_univ i)⟩,fun i ↦ (hv.2.1 i).2,
    hv.1.restrict_scalars (by
      intro a b h
      simpa [Complex.real_smul] using h)⟩

end BMSZ.Analysis.Polar.Lie
