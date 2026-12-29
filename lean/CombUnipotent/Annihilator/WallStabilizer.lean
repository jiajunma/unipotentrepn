import CombUnipotent.Annihilator.WallTransport
import CombUnipotent.Annihilator.WallExchange

/-! # Point stabilizers in the original permutation group
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem zero_walls_le (z : X) :
  Subgroup.closure (S.act '' {a | S.val a z = 0}) ≤ S.group := by
  rw [Subgroup.closure_le]
  rintro _ ⟨a, _, rfl⟩
  exact S.act_mem a

/-- Descend by simple walls through the given point. Neither the index
set nor the group is required to be finite. -/
theorem stabilizer {z : X} (hz : ∀ a, 0 ≤ S.val a z)
    (fix : ∀ a, S.val a z = 0 → S.act a z = z) (g : Equiv.Perm X) :
    (g ∈ S.group ∧ g z = z) ↔ g ∈ Subgroup.closure (S.act '' {a | S.val a z = 0}) := by
  let K := Subgroup.closure (S.act '' {a | S.val a z = 0})
  refine ⟨?_, fun h ↦ ⟨S.zero_walls_le z h, S.fixed_by_zero z fix h⟩⟩
  rintro ⟨hg, hgz⟩
  suffices aux : ∀ n : ℕ, ∀ u ∈ S.group, u z = z →
      (S.crossed (u S.base)).card = n → u ∈ K from aux _ g hg hgz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu huz hn
    by_cases h : ∃ a, S.val a (u S.base) < 0
    · obtain ⟨a, ha, hneg⟩ := S.simple_negative h
      have hzero := S.fixed_crossing hz hu huz hneg
      have hm : S.act a ∈ K := Subgroup.subset_closure ⟨a, hzero, rfl⟩
      have hd := S.descent ha hneg
      rw [hn] at hd
      have hf : (S.act a * u) z = z := by
        change S.act a (u z) = z
        rw [huz, fix a hzero]
      have hc := K.mul_mem hm (ih _ hd _ (S.group.mul_mem (S.act_mem a) hu) hf rfl)
      rwa [← mul_assoc, S.act_sq, one_mul] at hc
    · have he := S.chamber_free hu (fun a ↦ le_of_not_gt fun ha ↦ h ⟨a, ha⟩)
      rw [he]
      exact K.one_mem

theorem regular_free {z : X} (hz : ∀ a, 0 < S.val a z)
    {g : Equiv.Perm X} (hg : g ∈ S.group) (hgz : g z = z) : g = 1 := by
  apply S.chamber_free hg
  intro a
  exact le_of_not_gt fun h ↦
    (hz a).ne' (S.fixed_crossing (fun b ↦ (hz b).le) hg hgz h)

end BMSZ.Counting.Continuation.AV.WallSystem
