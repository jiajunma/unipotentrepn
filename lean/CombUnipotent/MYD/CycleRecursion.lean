import CombUnipotent.MYD.CycleParameter

/-! # The two-step identities on actual extended inputs

Here both descents are taken by the algorithm. Cases of smaller depth
are treated by Lemma 11.1 so we do not add redundant zero marks.
-/

namespace PBP

variable {τ υ ρ : PBP}

/-- The ordinary summand in (11.11). -/
def standardCycle (τ : PBP) (L : ACResult) (w : Fin 2) (n : ℕ) :=
  (ACResult.intermediate (L.pre w) τ n).family τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon

/-- The contribution (11.13) from the plus truncation. -/
def plusCycle (τ : PBP) (L : ACResult) :=
  (L.truncPlus.intermediate τ 0).family τ.paperTailSignature.1
    (τ.paperTailSignature.2 - 1) τ.epsilon

/-- The contribution (11.14) from the minus truncation. -/
def minusCycle (τ : PBP) (L : ACResult) :=
  (L.truncMinus.intermediate τ 0).family (τ.paperTailSignature.1 - 1)
    τ.paperTailSignature.2 τ.epsilon

theorem HasTail.middle (ht : τ.HasTail) (h : τ.IsDescent υ) :
    (υ.γ = .C ∨ υ.γ = .M) ∧ υ.γ = τ.γ.dualDescent := by
  rcases ht.orthogonal with e|e|e <;> simp [h.label,nextType,e,descentType,RootType.dualDescent]

theorem HasTail.two_steps (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hn : τ.depth ≠ 0) (hn' : υ.depth ≠ 0) (wp : PPSet) :
    τ.cycle wp = AC.step (AC.step (ρ.cycle ((wp.descend τ.γ).descend υ.γ))
      τ.γ.dualDescent υ.signature.1 υ.signature.1 0 (wp.descend τ.γ).epsilon)
      τ.γ τ.signature.1 τ.signature.2 τ.epsilon 0 := by
  have hm := (ht.middle h).1
  have hb := υ.signature_balanced hm
  rw [h.cycle_step hn,k.cycle_step hn',← hb,← (ht.middle h).2]
  have ho : ¬(τ.γ = .C ∨ τ.γ = .M) := by have := ht.orthogonal; grind
  rw [ite_eq_left hm,ite_eq_right ho]
  rcases hm with e|e <;> simp [AC.step,e]

theorem HasTail.inner_orthogonal (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    IsB ρ.γ ∨ ρ.γ = .D := by
  rcases ht with ⟨hg,_⟩|⟨hg,_⟩
  · exact .inl (twoShapesB hg h k).2.1
  · exact .inr (twoShapes hg h k).2.1

end PBP

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {b : ℕ} {τ υ ρ : PBP} {wp : PPSet} {y : DRCSymbol}

/-- All the alternatives in (11.8) for an actual double descent. -/
theorem prop_11_4_image (hi : OrbitInput (b :: dp) υ.γ)
    (hu : (υ,wp) ∈ extended (b :: dp) υ.γ)
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (he : b = first dp) (hy : ρ.paperTailSymbol = some y) :
    τ.BalancedImage y := by
  have ht' := (cm_tail hi hu (ht.middle h).1 k he).1
  obtain ⟨hc,hm⟩ := cm_tie_shape hi hu he
  rcases ht with ⟨hg,_⟩|⟨hg,_⟩
  · obtain ⟨hb,_,hp,hq,_⟩ := PBP.twoShapesB hg h k
    specialize hm hb
    rw [hp,hq,YoungDiagram.colLen_shiftLeft] at hm
    exact PBP.balanced_image_B hg h k hm.1 hm.2 ht' hy
  · obtain ⟨hd,_,hp,hq,_⟩ := PBP.twoShapes hg h k
    specialize hc hd
    rw [hp,hq,YoungDiagram.colLen_shiftLeft] at hc
    exact PBP.balanced_image_D hg h k hc ht' hy

/-- Formula (11.11), including the pre-twist and the actual half-difference
of BV columns in the intermediate orbit. -/
theorem lemma_11_5_a (hi : OrbitInput (b :: dp) υ.γ)
    (hu : (υ,wp.descend τ.γ) ∈ extended (b :: dp) υ.γ)
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hn : τ.depth ≠ 0) (hn' : υ.depth ≠ 0) (he : b ≠ first dp) :
    τ.cycle wp = τ.standardCycle (ρ.cycle ((wp.descend τ.γ).descend υ.γ))
      (wp.descend τ.γ).epsilon (standardParameter (b :: dp) υ.γ) := by
  rw [ht.two_steps h k hn hn']
  apply ACResult.standard_cycle _ _ _ _ _ _ _ (by omega)
  intro r hr
  refine ⟨ILS.TwoStepData.of_computeAC ht h k (ρ.computeAC_eq _) r hr,?_⟩
  simpa only [cmParameter,ite_eq_right he] using cm_parameter hi hu (ht.middle h).1 k r hr

/-- Formulas (11.12)--(11.14). Permutation keeps integral coefficients. -/
theorem lemma_11_5_b (hi : OrbitInput (b :: dp) υ.γ)
    (hu : (υ,wp.descend τ.γ) ∈ extended (b :: dp) υ.γ)
    (ht : τ.HasTail) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hn : τ.depth ≠ 0) (hn' : υ.depth ≠ 0) (he : b = first dp) :
    let L := ρ.cycle ((wp.descend τ.γ).descend υ.γ)
    (τ.cycle wp).Perm (τ.plusCycle L ++ τ.minusCycle L) := by
  dsimp only
  rw [ht.two_steps h k hn hn',cm_tie_primitive hi hu (ht.middle h).1 he]
  apply ACResult.split_cycle
  intro r hr
  refine ⟨ILS.TwoStepData.of_computeAC ht h k (ρ.computeAC_eq _) r hr,?_⟩
  simpa only [cmParameter,ite_eq_left he] using cm_parameter hi hu (ht.middle h).1 k r hr

end DualPart
