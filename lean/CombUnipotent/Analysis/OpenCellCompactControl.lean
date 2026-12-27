import CombUnipotent.Analysis.OpenCellCompactTransfer

/-! # Combining finitely many word bounds -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
variable {K E U Q : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : U →L[ℂ] U}

variable {I J : Type*} [Fintype I] {q : Seminorm ℂ E}

/-- The same list of words and constant work for a finite family of
estimates, with an arbitrary set of parameters in each estimate. -/
theorem joint_bound (f : I → E → J → ℝ)
    (h : ∀ i, ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧
      (∀ l, Word σ P (T l)) ∧ ∀ u r, 0 ≤ r → (∀ l, q (T l u) ≤ r) →
        ∀ k, f i u k ≤ C*r) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧
      (∀ l, Word σ P (T l)) ∧ ∀ u r, 0 ≤ r → (∀ l, q (T l u) ≤ r) →
        ∀ i k, f i u k ≤ C*r := by
  choose n T C hc ht he using h
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨_,fun l ↦ T (e.symm l).1 (e.symm l).2,∑ i, C i,
    Finset.sum_nonneg (fun i _ ↦ hc i),fun l ↦ ht _ _,fun u r hr h₀ i k ↦ ?_⟩
  have h₁ (l) : q (T i l u) ≤ r := by
    let F (t : Σ i, Fin (n i)) := q (T t.1 t.2 u)
    have hh : F (e.symm (e ⟨i,l⟩)) ≤ r := h₀ (e ⟨i,l⟩)
    rw [e.symm_apply_apply] at hh
    exact hh
  exact (he i _ _ hr h₁ k).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ ↦ hc i) (Finset.mem_univ i)) hr)

variable [TopologicalSpace K] [CompactSpace K] {τ : ℂ →+* ℂ} [RingHomIsometric τ]
  {j : U →SL[τ] Q} {J₀ : E →SL[τ] C(K,Q)}

omit [IsUniformAddGroup U] in
theorem Transfer.bound (h : Transfer ev σ P A)
    (he : ∀ u k, J₀ u k = j (ev (σ k u))) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      ∀ u r, 0 ≤ r → (∀ i, uniformNorm J₀ (T i u) ≤ r) →
        ∀ k, ‖j (A (ev (σ k u)))‖ ≤ C*r := by
  obtain ⟨n,T,C,hc,ht,h⟩ := h
  refine ⟨n,T,C,hc,ht,fun u r hr hu k ↦ ?_⟩
  obtain ⟨b,hb,hb'⟩ := h k
  rw [hb',map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hr)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smulₛₗ,norm_smul,RingHomIsometric.norm_map,← he]
  exact mul_le_mul_of_nonneg_left (((J₀ (T i u)).norm_coe_le_norm _).trans (hu i)) (norm_nonneg _)

end Compact
end BMSZ.Analysis.OpenCell
