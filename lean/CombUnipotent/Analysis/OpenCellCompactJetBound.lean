import CombUnipotent.Analysis.OpenCellCompactActual

/-! # Assembling uniform estimates for finite families of differential words -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E U : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : E →L[ℂ] E}

/-- A single seminorm on the fibre and finitely many compact derivatives
jointly control the whole family indexed by `J`. -/
def Bound (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K))
    {J : Type*} (f : E → J → ℝ) : Prop :=
  ∃ (q : Seminorm ℂ U) (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ),
    Continuous q ∧ 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      ∀ x r, 0 ≤ r → (∀ i k, q (ev (σ k (T i x))) ≤ r) → ∀ j, f x j ≤ C*r

def Tame (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K))
    (A : E →L[ℂ] E) : Prop :=
  ∀ p : Seminorm ℂ U, Continuous p → Bound ev σ P (fun x k ↦ p (ev (σ k (A x))))

variable {I J : Type*} {f : E → I → ℝ} {g : E → J → ℝ}

theorem Bound.combine (h : Bound ev σ P f) (h' : Bound ev σ P g) :
    Bound ev σ P (fun x ↦ Sum.elim (f x) (g x)) := by
  obtain ⟨q,n,T,C,hq,hc,ht,he⟩ := h
  obtain ⟨s,m,R,D,hs,hd,hr,hf⟩ := h'
  refine ⟨q ⊔ s,n+m,Fin.append T R,max C D,hq.sup hs,le_max_of_le_left hc,?_,
    fun x r hu hx j ↦ ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa only [Fin.append_left] using ht j
    · intro j; simpa only [Fin.append_right] using hr j
  · cases j with
    | inl j =>
      refine (he x _ hu ?_ j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)
      intro l k
      apply (le_sup_left (a := q) (b := s) _).trans
      simpa only [Fin.append_left] using hx (Fin.castAdd m l) k
    | inr j =>
      refine (hf x _ hu ?_ j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)
      intro l k
      apply (le_sup_right (a := q) (b := s) _).trans
      simpa only [Fin.append_right] using hx (Fin.natAdd n l) k

theorem Bound.finite [IsTopologicalAddGroup U] [Fintype I] {F : I → E → J → ℝ}
    (h : ∀ i, Bound ev σ P (F i)) :
    Bound ev σ P (fun x t ↦ F t.1 x t.2 : E → I × J → ℝ) := by
  choose q n T C hq hc ht he using h
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨Finset.univ.sup q,_,fun l ↦ T (e.symm l).1 (e.symm l).2,∑ i, C i,
    Seminorm.continuous_finsetSup (fun i _ ↦ hq i),Finset.sum_nonneg (fun i _ ↦ hc i),
    fun _ ↦ ht _ _,fun x r hr hx t ↦ ?_⟩
  refine (he t.1 x _ hr ?_ t.2).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ ↦ hc i) (Finset.mem_univ _)) hr)
  intro l k
  apply (Finset.le_sup (f := q) (Finset.mem_univ t.1) _).trans
  let z (v : Σ i, Fin (n i)) := T v.1 v.2
  have hh : (Finset.univ.sup q) (ev (σ k (z (e.symm (e ⟨t.1,l⟩)) x))) ≤ r :=
    hx (e ⟨t.1,l⟩) k
  rw [e.symm_apply_apply] at hh
  exact hh

theorem Bound.mono (h : Bound ev σ P f)
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ x t, 0 ≤ t → (∀ i, f x i ≤ t) → ∀ j, g x j ≤ C*t) :
    Bound ev σ P g := by
  obtain ⟨q,n,T,D,hq,hd,ht,h⟩ := h
  refine ⟨q,n,T,C*D,hq,mul_nonneg hc hd,ht,fun x r hr hx j ↦ ?_⟩
  rw [mul_assoc]
  exact he _ _ (mul_nonneg hd hr) (h _ _ hr hx) _

end Derivative

end Compact
end BMSZ.Analysis.OpenCell
