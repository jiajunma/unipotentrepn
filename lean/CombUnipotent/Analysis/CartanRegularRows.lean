import CombUnipotent.Analysis.CartanRegular

/-!
# Choosing rows in a stable graded space
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular

open RootDensity ClassicalSpace Module Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

structure Rows (W : Submodule ℂ V) (n : ℕ) where
  v : Fin n → V
  mem : ∀ i, v i ∈ W
  unit : ∀ i, C.h (v i) (v i) = 1
  ortho : ∀ i j, i ≠ j → C.h (v i) (v j) = 0
  real : C.ε * C.d = 1 → ∀ i, C.J (v i) = v i
  skew : C.ε * C.d = -1 → ∀ i j, C.h (v i) (C.J (v j)) = 0

theorem next_real {W : Submodule ℂ V} {n : ℕ} (D : Rows C W n)
    (hw : ∀ v ∈ W, C.J v ∈ W) (h : C.ε * C.d = 1) (hn : n < finrank ℂ W) :
    ∃ x ∈ W, C.h x x = 1 ∧ C.J x = x ∧ ∀ i, C.h x (D.v i) = 0 := by
  obtain ⟨v,hv,hne,ho⟩ := orthogonal_choice C W D.v (by simpa using hn)
  have hj (i) : C.h (C.J v) (D.v i) = 0 := by
    rw [← D.real h i,hJ,ho,map_zero]
  obtain ⟨x,hx,hx',he,hh⟩ : ∃ x ∈ W, x ≠ 0 ∧ C.J x = x ∧ ∀ i, C.h x (D.v i) = 0 := by
    by_cases he : v + C.J v = 0
    · refine ⟨Complex.I • v,W.smul_mem _ hv,smul_ne_zero Complex.I_ne_zero hne,?_,?_⟩
      · rw [map_smulₛₗ,Complex.conj_I,eq_neg_of_add_eq_zero_right he,neg_smul,smul_neg,neg_neg]
      · intro i
        rw [hsmul,ho,mul_zero]
    · refine ⟨v + C.J v,W.add_mem hv (hw v hv),he,?_,?_⟩
      · rw [map_add,C.J_sq,h,one_smul,add_comm]
      · intro i
        have h₁ := ho i
        have h₂ := hj i
        simp only [ClassicalSpace.h,map_add,LinearMap.add_apply] at h₁ h₂ ⊢
        rw [h₁,h₂,zero_add]
  obtain ⟨r,hr⟩ := unit_multiple C hx'
  exact ⟨_,W.smul_mem (r : ℂ) hx,hr,by rw [map_smulₛₗ,he,Complex.conj_ofReal],
    fun i ↦ by rw [hsmul,hh,mul_zero]⟩

theorem next_quaternionic {W : Submodule ℂ V} {n : ℕ} (D : Rows C W n)
    (hn : 2*n < finrank ℂ W) :
    ∃ x ∈ W, C.h x x = 1 ∧ (∀ i, C.h x (D.v i) = 0) ∧
      ∀ i, C.h x (C.J (D.v i)) = 0 := by
  let v : Bool × Fin n → V := fun a ↦ if a.1 then D.v a.2 else C.J (D.v a.2)
  obtain ⟨x,hx,hx',ho⟩ := orthogonal_choice C W v (by simpa using hn)
  obtain ⟨r,hr⟩ := unit_multiple C hx'
  refine ⟨_,W.smul_mem (r : ℂ) hx,hr,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [hsmul,show C.h x (D.v i) = 0 from ho (true,i),mul_zero]
  · rw [hsmul,show C.h x (C.J (D.v i)) = 0 from ho (false,i),mul_zero]

theorem rows (W : Submodule ℂ V) (hw : ∀ v ∈ W, C.J v ∈ W) (n : ℕ)
    (h₁ : C.ε * C.d = 1 → n ≤ finrank ℂ W)
    (h₂ : C.ε * C.d = -1 → 2*n ≤ finrank ℂ W) : Nonempty (Rows C W n) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
      fun _ i ↦ i.elim0,fun _ i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨D⟩ := ih (fun h ↦ by have := h₁ h; omega) (fun h ↦ by have := h₂ h; omega)
    obtain ⟨x,hx,hu,ho,hr,hs⟩ : ∃ x ∈ W, C.h x x = 1 ∧ (∀ i, C.h x (D.v i) = 0) ∧
        (C.ε * C.d = 1 → C.J x = x) ∧
        (C.ε * C.d = -1 → ∀ i, C.h x (C.J (D.v i)) = 0) := by
      by_cases h : C.ε * C.d = 1
      · obtain ⟨x,hx,hu,hr,ho⟩ := next_real C D hw h (h₁ h)
        exact ⟨_,hx,hu,ho,fun _ ↦ hr,fun he ↦ False.elim (by rw [h] at he; norm_num at he)⟩
      · have hs : C.ε * C.d = -1 := by
          rcases C.ε_cases with e|e <;> rcases C.d_cases with d|d <;> simp [d,e] at h ⊢
        obtain ⟨x,hx,hu,ho,hx'⟩ := next_quaternionic C D (by have := h₂ hs; omega)
        exact ⟨_,hx,hu,ho,fun he ↦ (h he).elim,fun _ ↦ hx'⟩
    refine ⟨Fin.cons x D.v,?_,?_,?_,?_,?_⟩
    · exact Fin.cases hx D.mem
    · exact Fin.cases hu D.unit
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · exact ho _
      · exact flip_zero C (ho _)
      · exact D.ortho _ _ (fun h ↦ hij (congrArg Fin.succ h))
    · intro h
      exact Fin.cases (hr h) (D.real h)
    · intro h i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact skew_J C h x
      · exact hs h _
      · exact flip_zero C (J_zero C (hs h _))
      · exact D.skew h _ _

end BMSZ.Analysis.Polar.Regular
