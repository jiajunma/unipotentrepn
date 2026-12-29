import CombUnipotent.Annihilator.WallSystem

/-! # Rewriting generated permutations by positive words
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem exists_word (p : I → Prop) {g : Equiv.Perm X} (hg : g ∈ Subgroup.closure (S.act '' {a | p a})) :
  ∃ l : List I, (∀ a ∈ l, p a) ∧ S.word l = g := by
  induction hg using Subgroup.closure_induction_left
  · exact ⟨[], by simp, by simp [WallSystem.word]⟩
  · rename_i x hx y hy ih
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨l, hl, rfl⟩ := ih
    refine ⟨a :: l, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · simp [WallSystem.word]
  · rename_i x hx y hy ih
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨l, hl, rfl⟩ := ih
    have hinv : (S.act a)⁻¹ = S.act a := by
      apply Equiv.ext
      intro z
      apply (S.act a).injective
      exact ((S.act a).apply_symm_apply z).trans (S.twice a z).symm
    refine ⟨a :: l, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · rw [hinv]
      simp [WallSystem.word]

end BMSZ.Counting.Continuation.AV.WallSystem
