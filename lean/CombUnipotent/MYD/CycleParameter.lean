import CombUnipotent.MYD.CycleBase
import CombUnipotent.MYD.StepData
import CombUnipotent.Orbit.Algorithm

/-!
# Selecting the branch of the actual cycle recursion

The first two BV columns, together with the discrepancy in Lemma 4.7,
determine both augmentation parameters for every term of the source.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {dp : DualPart} {b : ℕ} {τ υ ρ : PBP} {wp : PPSet} {γ : RootType}

theorem descent_input (h : OrbitInput (b :: dp) γ) (ht : (τ,wp) ∈ extended (b :: dp) γ)
    (hd : τ.IsDescent υ) :
    OrbitInput dp υ.γ ∧ (υ, wp.descend γ) ∈ extended dp υ.γ := by
  have hl : γ.IsLiftFrom υ.γ := by
    rw [← ((mem_extended _ _ _ _).mp ht).2.1, hd.label]
    exact τ.isLiftFrom_nextType
  have hh := descend_mem_extended ht hd
  rw [h.regular,List.tail_cons] at hh
  exact ⟨(descent_labels hl).2.2 h.tail,hh⟩

theorem orthogonal_tail (h : OrbitInput (b :: dp) τ.γ)
    (ht : (τ,wp) ∈ extended (b :: dp) τ.γ) (ho : PBP.IsB τ.γ ∨ τ.γ = .D) :
    τ.HasTail := by
  refine hasTail_of_extended ht (ho.imp_right fun hd ↦ ⟨hd,?_⟩)
  simpa [row,h.regular] using h.head_pos

/-- For the two types with a balanced signature this tests the tie of
the first two dual rows, allowing a missing second row. -/
theorem cm_extra (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M) :
    bvExtra (b :: dp) γ = if b = first dp then 1 else 0 := by
  have hb := h.head_pos
  cases dp with
  | nil => rcases hm with rfl|rfl <;> simp [bvExtra,balancedHead,hb.ne']
  | cons c ds =>
    rcases hm with rfl|rfl <;> by_cases he : b = c <;> simp [bvExtra,balancedHead,he]

theorem cm_tie_shape (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (he : b = first dp) :
    (υ.γ = .C → υ.P.shape.colLen 0 = υ.Q.shape.colLen 0 + 1) ∧
    (υ.γ = .M → υ.Q.shape.colLen 0 = υ.P.shape.colLen 0 ∧ 0 < υ.P.shape.colLen 0) := by
  obtain ⟨_,_,hp,hq⟩ := (mem_extended _ _ _ _).mp ht
  have hh := shapes_pair (b :: dp) υ.γ ∅ 0
  have hb := h.head_pos
  have hr := h.head_mod
  have hr₁ : row (b :: dp) 1 = b := by rw [row,h.regular]; rfl
  have hr₂ : row (b :: dp) 2 = b := by
    rw [row,h.regular,he]; cases dp <;> rfl
  rw [hp,hq]
  constructor
  all_goals
    intro hg
    simp [hg,leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart,hr₁,hr₂] at hr hh ⊢
    omega

theorem cm_source_orthogonal (hm : υ.γ = .C ∨ υ.γ = .M) (k : υ.IsDescent ρ) :
    PBP.IsB ρ.γ ∨ ρ.γ = .D := by
  rcases hm with hg|hg
  · right; simp [k.label,PBP.nextType,hg,PBP.descentType]
  · left
    rw [k.label,PBP.nextType,dite_eq_left hg,PBP.descentType_M]
    split <;> simp [PBP.IsB]

theorem cm_tail (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (he : b = first dp) :
    ρ.HasTail ∧ (PBP.IsB ρ.γ ∨ ρ.γ = .D) := by
  obtain ⟨hi,hρ⟩ := descent_input h ht k
  have ho := cm_source_orthogonal hm k
  refine ⟨?_,ho⟩
  cases dp with
  | nil => exact (h.head_pos.ne' he).elim
  | cons c ds => exact orthogonal_tail hi hρ ho

theorem cm_tie_primitive (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (he : b = first dp) : wp.epsilon = 0 := by
  have hn : 0 ∉ wp := by
    intro hi
    have hw := ((mem_extended _ _ _ _).mp ht).1
    have hl := (hw 1 ((wp.hasPair_one υ.γ).mpr ⟨hm,hi⟩)).1
    have hr₁ : row (b :: dp) 1 = b := by rw [row,h.regular]; rfl
    have hr₂ : row (b :: dp) 2 = b := by rw [row,h.regular,he]; cases dp <;> rfl
    exact lt_irrefl b (by simpa only [hr₁,hr₂] using hl)
  simp [PPSet.epsilon,hn]

/-- The multiplicity of a new row pair in the standard lift. -/
def standardParameter (dp : DualPart) (γ : RootType) : ℕ :=
  (first (bvCols dp γ) - second (bvCols dp γ)) / 2

/-- The exceptional value -1 forces the split lift in (11.12).
This expression is constant on the entire computed source cycle. -/
def cmParameter (b : ℕ) (dp : DualPart) (γ : RootType) : ℤ :=
  if b = first dp then -1 else ↑(standardParameter (b :: dp) γ)

theorem cm_parameter (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (r : ℤ × ILS) (hr : r ∈ ρ.cycle (wp.descend υ.γ)) :
    let n : ℤ := υ.signature.1
    n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = cmParameter b dp υ.γ ∧
    n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = cmParameter b dp υ.γ := by
  obtain ⟨hi,hρ⟩ := descent_input h ht k
  have hl : υ.γ.IsLiftFrom ρ.γ := k.label.symm ▸ υ.isLiftFrom_nextType
  have hv := (ρ.cycle_valid_sign _ r hr).1
  have hs := computeAC_shape hi hρ (ρ.computeAC_eq _) r hr
  have ho : oddFree (ordinary υ.γ) = false := by rcases hm with e|e <;> rw [e] <;> rfl
  have hu := (situation_bv h hl hv hs).cm_base ho
  have he : (cols r.2.unmark).sum - (bvCols (b :: dp) υ.γ).tail.sum =
      if b = first dp then 1 else 0 := by
    have hd : orbitDescent (b :: dp) υ.γ = dp := by cases υ.γ <;> rfl
    have hd' := bvCols_dimension_step h
    rw [hd] at hd'
    rw [hs.size (bvCols_spec hi).sorted,(descent_labels hl).2.1,
      (bvCols_spec h.tail).dimension,hd',Nat.add_sub_cancel_left,
      cm_extra h hm]
  have hn : (bvCols (b :: dp) υ.γ).sum / 2 = υ.signature.1 := by
    rw [(bvCols_spec h).dimension,← extended_dimension h ht, ← υ.signature_balanced hm]
    omega
  dsimp only at hu ⊢
  rw [he,hn] at hu
  rw [unmark_sig,unmark_fc,cmParameter]
  split
  · rename_i htie
    simp [htie,base,eqPair,Prod.ext_iff] at hu
    omega
  · rename_i htie
    simp [htie,base,eqPair,Prod.ext_iff] at hu
    unfold standardParameter
    omega

end DualPart
