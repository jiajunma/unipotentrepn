import CombUnipotent.MYD.TwoStep
import CombUnipotent.MYD.AlgorithmTail

/-!
# Obtaining TwoStepData from two checked descents
The first column deleted by the second descent supplies the same diagonal
offset as the corrected two-step signature formulas.
-/

namespace ILS

private theorem card_after_column (μ : YoungDiagram) :
    μ.shiftLeft.cells.card + μ.colLen 0 = μ.cells.card := by
  have h : μ.shiftLeft.cells.card = (μ.cells.filter (fun z ↦ ¬ z.2 = 0)).card := by
    refine Finset.card_bij (fun z _ ↦ (z.1, z.2 + 1)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      simpa [YoungDiagram.mem_shiftLeft] using hij
    · simp [Prod.ext_iff]
    · rintro ⟨i, _ | j⟩ h
      · simp at h
      · exact ⟨(i, j), by simpa [YoungDiagram.mem_shiftLeft] using h, rfl⟩
  rw [add_comm, h, YoungDiagram.colLen_eq_card, YoungDiagram.col,
    Finset.card_filter_add_card_filter_not]

private theorem orthogonal_size (ρ : PBP)
    (ho : ρ.γ = .Bplus ∨ ρ.γ = .Bminus ∨ ρ.γ = .D) :
    ρ.signature.1 + ρ.signature.2 =
      2 * (ρ.P.shape.cells.card + ρ.Q.shape.cells.card) + (if ρ.γ = .D then 0 else 1) := by
  rw [ρ.P.card_eq_sum_countSym, ρ.Q.card_eq_sum_countSym]
  rcases ho with hg | hg | hg <;> simp [PBP.signature, hg] <;> omega

private theorem balanced_size (υ : PBP) (hc : υ.γ = .C ∨ υ.γ = .M) :
    υ.signature.1 = υ.P.shape.cells.card + υ.Q.shape.cells.card := by
  rw [υ.P.card_eq_sum_countSym, υ.Q.card_eq_sum_countSym]
  rcases hc with hg | hg <;> simp [PBP.signature, hg] <;> omega

variable {τ υ ρ : PBP} {E : ILS}

private theorem labels_D (hg : τ.γ = .D) (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    υ.γ = .C ∧ ρ.γ = .D := by
  have hu : υ.γ = .C := by
    rw [h.label, PBP.nextType]
    simp [hg, PBP.descentType]
  refine ⟨hu, ?_⟩
  rw [k.label, PBP.nextType]
  simp [hu, PBP.descentType]

private theorem labels_B (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    υ.γ = .M ∧ (ρ.γ = .Bplus ∨ ρ.γ = .Bminus) := by
  have hu : υ.γ = .M := by
    rw [h.label, PBP.nextType]
    rcases hg with ht | ht <;> simp [ht, PBP.descentType]
  refine ⟨hu, ?_⟩
  have hh := υ.isLiftFrom_nextType
  rw [← k.label, hu] at hh
  rcases hh with e | e
  · exact .inl e
  · cases hh : ρ.γ <;> simp [hh, RootType.dualDescent] at e ⊢

/-- In D the second step removes the first right column, which has not
changed on the first descent. -/
theorem offset_shape_D (hg : τ.γ = .D) (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    2 * (υ.signature.1 : ℤ) =
      2 * (τ.Q.shape.colLen 0 : ℤ) + ρ.signature.1 + ρ.signature.2 := by
  obtain ⟨hu, hr⟩ := labels_D hg h k
  have hq : υ.Q.shape = τ.Q.shape := by
    rw [h.shapeQ]; simp [PBP.nextShapeQ, hg, PBP.descentSide]
  have h₁ := balanced_size υ (.inl hu)
  have h₂ := orthogonal_size ρ (.inr (.inr hr))
  rw [k.shapeP, k.shapeQ] at h₂
  simp [PBP.nextShapeP, PBP.nextShapeQ, hu, hr, PBP.descentSide] at h₂
  rw [← hq]
  have := card_after_column υ.Q.shape
  omega

/-- In B the second step removes the first left column. The additional
B label contributes one to the orthogonal dimension, giving offset 2a−1. -/
theorem offset_shape_B (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    2 * (υ.signature.1 : ℤ) =
      (2 * (τ.P.shape.colLen 0 : ℤ) - 1) + ρ.signature.1 + ρ.signature.2 := by
  obtain ⟨hu, hr⟩ := labels_B hg h k
  have hp : υ.P.shape = τ.P.shape := by
    rw [h.shapeP]
    rcases hg with ht | ht <;> simp [PBP.nextShapeP, ht, PBP.descentSide]
  have h₁ := balanced_size υ (.inr hu)
  have h₂ := orthogonal_size ρ (hr.imp_right Or.inl)
  have hd : ρ.γ ≠ .D := by rcases hr with a | a <;> simp [a]
  rw [k.shapeP, k.shapeQ] at h₂
  simp [PBP.nextShapeP, PBP.nextShapeQ, hu, hd, PBP.descentSide] at h₂
  rw [← hp]
  have := card_after_column υ.P.shape
  omega

theorem TwoStepData.of_descent_D (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (he : E.sign = ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ))) :
    TwoStepData τ E υ.signature.1 τ.signature.1 τ.signature.2 := by
  have hs := PBP.twoStep_signature_D hg h k
  have hp := congrArg Prod.fst hs
  have hq := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hp hq
  have hr := (labels_D hg h k).2
  have hn := offset_shape_D hg h k
  have ho := ρ.signature_sum_D hr
  refine ⟨.inr (.inr hg), ?_, ?_, ?_⟩
  · rw [he, if_pos hg]; dsimp; omega
  · rw [he]; dsimp; omega
  · rw [he]; dsimp; omega

theorem TwoStepData.of_descent_B (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (he : E.sign = ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ))) :
    TwoStepData τ E υ.signature.1 τ.signature.1 τ.signature.2 := by
  have hs := PBP.twoStep_signature_B hg h k hl
  have hp := congrArg Prod.fst hs
  have hq := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hp hq
  have hr := (labels_B hg h k).2
  have hn := offset_shape_B hg h k
  have ho := orthogonal_size ρ (hr.imp_right Or.inl)
  have hd : ρ.γ ≠ .D := by rcases hr with a | a <;> simp [a]
  rw [if_neg hd] at ho
  have ht : τ.γ ≠ .D := by rcases hg with a | a <;> simp [a]
  refine ⟨hg.imp_right Or.inl, ?_, ?_, ?_⟩
  · rw [he, if_neg ht]; dsimp; omega
  · rw [he]; dsimp; omega
  · rw [he]; dsimp; omega

/-- No separate parity, shape or tail-signature assumptions remain. -/
theorem TwoStepData.of_descent (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (he : E.sign = ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ))) :
    TwoStepData τ E υ.signature.1 τ.signature.1 τ.signature.2 := by
  rcases ht with ⟨hg, hl⟩ | ⟨hg, _⟩
  · exact of_descent_B hg h k hl he
  · exact of_descent_D hg h k he

/-- An actual output of the inner computation supplies the sign hypothesis. -/
theorem TwoStepData.of_computeAC {wp : PPSet} {ac : ACResult}
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hc : ρ.computeAC wp = some ac) (r : ℤ × ILS) (hr : r ∈ ac) :
    TwoStepData τ r.2 υ.signature.1 τ.signature.1 τ.signature.2 :=
  of_descent ht h k (PBP.computeAC_valid_sign hc r hr).2

/-- The branch parameter is determined by the total first column of the
computed diagram and the height of the column removed at the second step. -/
theorem inner_parameters_of_computeAC {wp : PPSet} {ac : ACResult}
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hc : ρ.computeAC wp = some ac) (r : ℤ × ILS) (hr : r ∈ ac) :
    let n : ℤ := υ.signature.1
    let c : ℤ := if τ.γ = .D then 2 * (τ.Q.shape.colLen 0 : ℤ)
      else 2 * (τ.P.shape.colLen 0 : ℤ) - 1
    let f := firstColSign r.2
    let s := sign r.2
    n - s.1 - f.2 = n - s.2 - f.1 ∧
    2 * (n - s.1 - f.2) = c - (f.1 + f.2) := by
  obtain ⟨hv, hs⟩ := PBP.computeAC_valid_sign hc r hr
  have ho : r.2.IsOrthogonal := by
    rcases ht with ⟨hg, _⟩ | ⟨hg, _⟩
    · rcases (labels_B hg h k).2 with he | he <;> rw [he] at hv <;> exact hv
    · rw [(labels_D hg h k).2] at hv
      exact hv
  have hd := ho.sign_diff
  rw [hs] at hd
  dsimp only
  rw [hs]
  rcases ht with ⟨hg, _⟩ | ⟨hg, _⟩
  · have hn := offset_shape_B hg h k
    have he : τ.γ ≠ .D := by rcases hg with e | e <;> simp [e]
    rw [if_neg he]
    dsimp only
    omega
  · have hn := offset_shape_D hg h k
    rw [if_pos hg]
    dsimp only
    omega

end ILS
