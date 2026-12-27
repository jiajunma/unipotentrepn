import CombUnipotent.Analysis.OpenCellCompactJetOrder

/-! # Higher-order compact control from first derivatives and commutators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E U : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : E →L[ℂ] E}
variable {D : Set (E →L[ℂ] E)} {n : ℕ} [IsTopologicalAddGroup U]

omit [IsTopologicalAddGroup U] [ContinuousSMul ℂ E] in
theorem Tame.id : Tame ev σ P (.id ℂ E) := by
  intro p hp
  exact ⟨p,1,fun _ ↦ .id ℂ E,1,hp,zero_le_one,fun _ ↦ .identity,
    fun _ _ _ h k ↦ by rw [one_mul]; exact h 0 k⟩

omit [IsTopologicalAddGroup U] [ContinuousSMul ℂ E] in
theorem Tame.right (h : Tame ev σ P A) (w : Word σ P B) : Tame ev σ P (A.comp B) := by
  intro p hp
  obtain ⟨q,m,T,C,hq,hc,ht,he⟩ := h _ hp
  exact ⟨q,m,fun i ↦ (T i).comp B,C,hq,hc,fun i ↦ (ht i).comp w,
    fun x ↦ he (B x)⟩

omit [IsTopologicalAddGroup U] [ContinuousSMul ℂ E] in
theorem Tame.add (h : Tame ev σ P A) (h' : Tame ev σ P B) :
    Tame ev σ P (A+B) := by
  intro p hp
  apply ((h _ hp).combine (h' _ hp)).mono (show (0 : ℝ) ≤ 2 by norm_num)
  intro x t _ ht k
  change p (ev (σ k (A x + B x))) ≤ _
  rw [map_add,map_add,two_mul]
  exact (map_add_le_add p _ _).trans (add_le_add (ht (.inl k)) (ht (.inr k)))

omit [IsTopologicalAddGroup U] in
theorem Tame.smul (c : ℂ) (h : Tame ev σ P A) :
    Tame ev σ P (c • A) := by
  intro p hp
  apply (h _ hp).mono (norm_nonneg c)
  intro x t _ ht k
  change p (ev (σ k (c • A x))) ≤ _
  rw [map_smul,map_smul,map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (ht k) (norm_nonneg _)

/-- A first derivative costs at most one compact derivative in the sup
norm, and commuting any of the latter past a generator preserves order. -/
def First (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K))
    (D : Set (E →L[ℂ] E)) : Prop :=
  ∀ A ∈ D, ∀ p : Seminorm ℂ U, Continuous p →
    ∃ (q : Seminorm ℂ U) (m : ℕ) (T : Fin m → E →L[ℂ] E) (C : ℝ),
      Continuous q ∧ 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      (∀ i B, B ∈ D → Order D 1 (bracket (T i) B)) ∧
      ∀ x r, 0 ≤ r → (∀ i k, q (ev (σ k (T i x))) ≤ r) → ∀ k, p (ev (σ k (A x))) ≤ C*r

theorem First.step (h : First ev σ P D) (ha : A ∈ D) (hb : Order D n B)
    (ih : ∀ C, Order D n C → Tame ev σ P C) : Tame ev σ P (A.comp B) := by
  intro p hp
  obtain ⟨q,m,T,C,hq,hc,ht,hs,he⟩ := h _ ha p hp
  have hh (i) : Tame ev σ P ((T i).comp B) := by
    have e : (T i).comp B = bracket (T i) B + B.comp (T i) := (sub_add_cancel _ _).symm
    rw [e]
    exact (ih _ (hb.commutator (hs i))).add ((ih _ hb).right (ht i))
  have hi : Bound ev σ P (fun x t ↦ q (ev (σ t.2 (T t.1 (B x)))) : E → Fin m × K → ℝ) :=
    Bound.finite (F := fun i x k ↦ q (ev (σ k (T i (B x))))) (fun i ↦ hh i q hq)
  apply hi.mono hc
  exact fun x t hr hx ↦ he (B x) t hr (fun i k ↦ hx (i,k))

theorem First.all (h : First ev σ P D) (ha : Order D n A) : Tame ev σ P A := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    induction ha with
    | id => exact .id
    | add _ _ u v => exact .add (u ih) (v ih)
    | smul c _ u => exact .smul c (u ih)
    | step e w _ => exact h.step e w (fun _ hw ↦ ih _ (Nat.lt_succ_self _) hw)

end Derivative

end Compact
end BMSZ.Analysis.OpenCell
