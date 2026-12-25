import CombUnipotent.MYD.DescentTotal
import CombUnipotent.MYD.BalancedTail
import CombUnipotent.MYD.FirstPair

/-! # The initial cases for Proposition 11.8

A single B row has a tail even at size zero. When the first descent
is empty, the second weight of the tail is one more than the negative
index of the form. This difference matters for the minus truncation.
-/

namespace PBP

variable {τ υ ρ : PBP} {x : DRCSymbol}

theorem HasTail.orthogonal (ht : τ.HasTail) :
    τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D := by unfold HasTail at ht; tauto

theorem empty_cols (h : τ.depth = 0) :
    τ.P.shape.colLen 0 = 0 ∧ τ.Q.shape.colLen 0 = 0 := by
  obtain ⟨hp,hq⟩ := τ.depth_zero.mp h
  rw [hp,hq]
  have hb : (⊥ : YoungDiagram).colLen 0 = 0 := Nat.eq_zero_of_not_pos fun hn ↦
    YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr hn)
  exact ⟨hb,hb⟩

theorem IsDescent.empty (h : τ.IsDescent υ) (he : τ.depth = 0) : υ.depth = 0 := by
  obtain ⟨hp,hq⟩ := τ.depth_zero.mp he
  rw [υ.depth_zero,h.shapeP,h.shapeQ,nextShapeP,nextShapeQ,hp,hq]
  cases descentSide τ.γ <;> exact ⟨rfl,rfl⟩

theorem empty_signature (he : τ.depth = 0) :
    ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) = tag τ.γ := by
  have hv := τ.cycle_valid_sign ∅
  rw [τ.cycle_empty _ he] at hv
  cases hg : τ.γ <;> rw [hg] at hv <;> exact (hv _ List.mem_cons_self).2.symm

theorem empty_tail_B (he : τ.depth = 0) (hg : IsB τ.γ) :
    τ.paperTailSymbol = some (if τ.γ = .Bplus then .c else .s) := by
  obtain ⟨hp,hq⟩ := empty_cols he
  rw [paperTailSymbol,full_B hg]
  simp only [tailExtraB, hp, true_or, ite_true, excessB,tailLen_B,hq]
  rfl

theorem empty_tests (he : τ.depth = 0) (ht : τ.HasTail)
    (hx : τ.paperTailSymbol = some x) (wp : PPSet) : (τ.cycle wp).TailTests x := by
  rw [τ.cycle_empty _ he]
  rcases ht with ⟨hg,_⟩|⟨_,hl⟩
  · rw [empty_tail_B he hg] at hx
    rcases hg with e|e <;> simp [e] at hx <;> subst x <;> rw [e] <;> unfold ACResult.TailTests <;> decide
  · have := empty_cols he
    omega

theorem IsDescent.single (h : τ.IsDescent υ) (hn : τ.depth ≠ 0)
    (he : υ.depth = 0) (ht : τ.HasTail) (wp : PPSet) :
    τ.cycle wp = [(1, [(↑τ.signature.1,
      if τ.epsilon = 1 then -(τ.signature.2 : ℤ) else ↑τ.signature.2)])] := by
  have hu : υ.γ = if τ.γ = .D then .C else .M := by
    rcases ht.orthogonal with hg|hg|hg <;> simp [h.label,nextType,descentType,hg]
  rw [h.cycle_step hn,υ.cycle_empty _ he,hu]
  exact lemma_11_1_a_r1_one _ ht.orthogonal _ _ (by omega) (by omega) _ _

theorem single_weights (h : τ.IsDescent υ) (he : υ.depth = 0) (ht : τ.HasTail) :
    (τ.signature.1 : ℤ) = τ.paperTailSignature.1 ∧
    (τ.epsilon = 0 → 1 ≤ τ.signature.2) := by
  let ρ := υ.descended
  have k : υ.IsDescent ρ := υ.isDescent_descended
  have hr := empty_signature (k.empty he)
  obtain ⟨hp,hq⟩ := empty_cols he
  have hd (e : τ.epsilon = 0) := (d_mem_iff ht).mpr e
  have hw := ACResult.tail_second_weight τ.paperTailSymbols
  change _ ≤ τ.paperTailSignature.2 at hw
  rcases ht with ⟨hg,hl⟩|⟨hg,_⟩
  · obtain ⟨hm,_,hp',_⟩ := twoShapesB hg h k
    rw [hp'] at hp
    have hb : ρ.γ = .Bplus := by
      rw [k.label,nextType,dite_eq_left hm,descentType_M,ite_eq_right]
      rintro ⟨z,hz⟩
      have hh := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hz).1
      rw [(υ.depth_zero.mp he).1] at hh
      exact YoungDiagram.notMem_bot _ hh
    have hs := twoStep_signature_B hg h k hl
    rw [hr,hb,hp] at hs
    simp [tag,Prod.ext_iff] at hs
    refine ⟨by omega,fun e ↦ ?_⟩
    have hm' : .c ∈ τ.paperTailSymbols ∨ .s ∈ τ.paperTailSymbols := by
      rw [full_B hg]
      by_cases hγ : τ.γ = .Bplus <;> simp [tailExtraB,hp,hγ]
    rw [ite_eq_left (hd e),ite_eq_left hm'] at hw
    omega
  · obtain ⟨_,hd',_,hq',_⟩ := twoShapes hg h k
    rw [hq'] at hq
    have hs := twoStep_signature_D hg h k
    rw [hr,hd',hq] at hs
    simp [tag,Prod.ext_iff] at hs
    refine ⟨by omega,fun e ↦ ?_⟩
    rw [ite_eq_left (hd e)] at hw
    split at hw <;> omega

theorem single_tests (h : τ.IsDescent υ) (hn : τ.depth ≠ 0) (he : υ.depth = 0)
    (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x) (wp : PPSet) :
    (τ.cycle wp).TailTests x := by
  obtain ⟨hp,hq⟩ := single_weights h he ht
  have hs := paperTailSignature_fst_zero_iff ht
  have hd := epsilon_zero_iff_paperTailSymbol_d ht
  rw [hx, Option.some.injEq, ← hp] at hs
  rw [hx, Option.some.injEq] at hd
  rw [h.single hn he ht]
  simp only [ACResult.TailTests,ACResult.truncPlus,ACResult.truncMinus,List.filterMap_cons,
    List.filterMap_nil]
  by_cases hε : τ.epsilon = 0
  · simp [hε] at hd ⊢
    have := hq hε
    grind
  · have hε' : τ.epsilon = 1 := by omega
    simp [hε'] at hd ⊢
    grind

end PBP
