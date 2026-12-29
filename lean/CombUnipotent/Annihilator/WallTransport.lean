import CombUnipotent.Annihilator.WallGenerators

/-! # Permutation of normalized tests and fixed boundary points
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

/-- Every group element permutes the normalized tests up to their
individual nonzero scale factors. -/
theorem pull_permutation {g : Equiv.Perm X} (hg : g ∈ S.group) :
    ∃ σ : Equiv.Perm I, ∀ a x, S.val a (g x) = S.val a (g S.base) * S.val (σ a) x := by
  obtain ⟨l, hl, rfl⟩ := S.simple_word hg
  clear hl hg
  induction l with
  | nil =>
    exact ⟨1, by simp [word, S.unit]⟩
  | cons b l ih =>
    obtain ⟨p, hp⟩ := ih
    let e : Equiv.Perm I := ⟨S.pull b, S.pull b, S.pull_twice b, S.pull_twice b⟩
    refine ⟨e.trans p, fun a x ↦ ?_⟩
    rw [S.word_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, S.transport b a,
      S.transport b a (S.word l S.base), hp (S.pull b a) x, mul_assoc]
    rfl

theorem fixed_crossing {z : X} (hz : ∀ a, 0 ≤ S.val a z)
    {g : Equiv.Perm X} (hg : g ∈ S.group) (hgz : g z = z)
    {a : I} (ha : S.val a (g S.base) < 0) : S.val a z = 0 := by
  obtain ⟨p, hp⟩ := S.pull_permutation hg
  have he := hp a z
  rw [hgz] at he
  exact le_antisymm (he.trans_le (mul_nonpos_of_nonpos_of_nonneg ha.le (hz _))) (hz a)

end BMSZ.Counting.Continuation.AV.WallSystem
