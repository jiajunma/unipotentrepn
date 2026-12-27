import CombUnipotent.Analysis.OpenCellCompactJetBracket

/-! # Compact and vertical directions control the first order -/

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
variable {D : Set (E →L[ℂ] E)} {C : Set (E →L[ℂ] E)}


/-- At the identity a vertical derivative acts on the value of a section. -/
def Vertical (ev : E →L[ℂ] U) (A : E →L[ℂ] E) : Prop :=
  ∃ T : U →L[ℂ] U, ∀ x, ev (A x) = T (ev x)

omit [UniformSpace U] in
theorem seminorm_sum {I : Type*} (p : Seminorm ℂ U) (s : Finset I)
    (a : I → ℂ) (u : I → U) (r : ℝ) (h : ∀ j, p (u j) ≤ r) :
    p (∑ j ∈ s, a j • u j) ≤ (∑ j ∈ s, ‖a j‖)*r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul]
    refine (map_add_le_add p _ _).trans (add_le_add ?_ ih)
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

def Elementary (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (C₀ : Set (E →L[ℂ] E))
    {J : Type*} (f : E → J → ℝ) : Prop :=
  ∃ (q : Seminorm ℂ U) (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ),
    Continuous q ∧ 0 ≤ C ∧ (∀ i, T i = .id ℂ E ∨ T i ∈ C₀) ∧
      ∀ x r, 0 ≤ r → (∀ i k, q (ev (σ k (T i x))) ≤ r) → ∀ j, f x j ≤ C*r


variable {I J : Type*}

omit [ContinuousSMul ℂ E] in
theorem Elementary.finite {C₀ : Set (E →L[ℂ] E)} [IsTopologicalAddGroup U] [Fintype I] {F : I → E → J → ℝ}
    (h : ∀ i, Elementary ev σ C₀ (F i)) :
    Elementary ev σ C₀ (fun x t ↦ F t.1 x t.2 : E → I × J → ℝ) := by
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


variable [TopologicalSpace K] [CompactSpace K]

omit [Group K] in
theorem Along.uniform {n : ℕ} {c : Fin n → K → ℂ} (hc : ∀ j, Along P (c j)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k, (∑ j, ‖c j k‖) ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_range
    (continuous_finsetSum Finset.univ (fun j _ ↦ (hc j).1.norm))).bddAbove
  exact ⟨max 0 R,le_max_left _ _,fun k ↦ (hR (Set.mem_range_self k)).trans (le_max_right _ _)⟩

omit [ContinuousSMul ℂ E] in
theorem Change.elementary (h : Change σ P C) (ha : A ∈ C ∨ Vertical ev A)
    (p : Seminorm ℂ U) (hp : Continuous p) :
    Elementary ev σ C (fun x k ↦ p (ev (A (σ k x)))) := by
  rcases ha with ha | ⟨T,hT⟩
  · obtain ⟨n,T,c,hT,hc,he⟩ := h _ ha
    obtain ⟨R,hr,hR⟩ := Along.uniform hc
    refine ⟨p,n,T,R,hp,hr,fun j ↦ .inr (hT _), fun x r hu hx k ↦ ?_⟩
    have g (k l : K) (x) : σ k (σ l x) = σ (k*l) x := by rw [map_mul]; rfl
    have e := congrArg (fun z ↦ σ k z) (he k⁻¹ (σ k x))
    have e₀ (z : E) : σ 1 z = z := by rw [map_one]; rfl
    simp only [g,mul_inv_cancel,inv_mul_cancel,e₀,map_sum,map_smul] at e
    change p (ev (A (σ k x))) ≤ _
    rw [e,map_sum]
    simp only [map_smul]
    exact (seminorm_sum p _ _ _ _ (fun j ↦ hx j k)).trans
      (mul_le_mul_of_nonneg_right (hR k⁻¹) hu)
  · refine ⟨p.comp T.toLinearMap,1,fun _ ↦ .id ℂ E,1,hp.comp T.continuous,
      zero_le_one,fun _ ↦ .inl rfl,fun x r _ hx k ↦ ?_⟩
    change p (ev (A (σ k x))) ≤ _
    rw [hT,one_mul]
    exact hx 0 k

theorem Change.first [T2Space E] [IsTopologicalAddGroup U]
    (h : Change σ P D) (g : Change σ P (generators σ P))
    (hz : ∀ p ∈ P, p 0 = 1)
    (hv : ∀ A ∈ D, A ∈ generators σ P ∨ Vertical ev A) : First ev σ P D := by
  intro A ha p hp
  obtain ⟨n,T,c,hT,hc,he⟩ := h _ ha
  obtain ⟨R,hr,hR⟩ := Along.uniform hc
  obtain ⟨q,m,Z,B,hq,hb,hz',hQ⟩ := Elementary.finite
    (F := fun j x k ↦ p (ev (T j (σ k x))))
    (fun j ↦ g.elementary (hv _ (hT j)) p hp)
  refine ⟨q,m,Z,R*B,hq,mul_nonneg hr hb,?_,?_,fun x r hu hx k ↦ ?_⟩
  · intro j
    rcases hz' j with e | ⟨a,ha,hA⟩
    · rw [e]; exact .identity
    · exact .derivative ha hA
  · intro j V hV
    rcases hz' j with e | ha
    · rw [e,bracket,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,sub_self]
      exact .zero _
    · exact h.commute hz ha hV
  · rw [he,map_sum,mul_assoc]
    simp only [map_smul]
    exact (seminorm_sum p _ _ _ _ (fun j ↦ hQ x r hu hx (j,k))).trans
      (mul_le_mul_of_nonneg_right (hR k) (mul_nonneg hb hu))


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
