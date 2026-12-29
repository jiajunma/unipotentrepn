import CombUnipotent.Analysis.IntegralTenHowe
import CombUnipotent.Theory.SiegelLengthImages

/-! # Both chain conditions from a bound on complete filtrations -/

namespace BMSZ.Theory.SiegelResidual
open BMSZ BMSZ.Theory BMSZ.Theory.SiegelResidual
open BMSZ.Analysis.SectionTen.InductionStep

/-- The greatest length of a chain to each subspace is strictly increasing and bounded. -/
theorem chains_of_bound {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T1Space X] {t : G →* (X →L[ℂ] X)}
    {l : ℕ} (h : AtMost t l) :
  ACC t ∧ WellFounded ((· < ·) : Invariant t → _ → Prop) := by
  classical
  have hb : Subrepresentation t ⊥ :=
    ⟨isClosed_singleton, fun g x hx => by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]⟩
  have ht : Subrepresentation t ⊤ :=
    ⟨isClosed_univ, fun _ _ _ => Submodule.mem_top⟩
  have cap : ∀ {M n}, Chain t ⊥ M n → n ≤ l := by
    intro M n hn
    obtain ⟨u, hu, hnu, _⟩ := SiegelLength.extend hn ht le_top
    exact hnu.trans (h u hu)
  let height : Invariant t → ℕ := fun M => Nat.findGreatest (Chain t ⊥ M.val) l
  have realized : ∀ M : Invariant t, Chain t ⊥ M.val (height M) := by
    intro M
    obtain ⟨_, hu, _, _⟩ :=
      SiegelLength.extend (Chain.start hb) M.property bot_le
    change Chain t ⊥ M.val (Nat.findGreatest (Chain t ⊥ M.val) l)
    exact Nat.findGreatest_spec (cap hu) hu
  have hle : ∀ {M : Invariant t} {n : ℕ},
      Chain t ⊥ M.val n → n ≤ height M := by
    intro M n hn
    change n ≤ Nat.findGreatest (Chain t ⊥ M.val) l
    exact Nat.le_findGreatest (cap hn) hn
  have hheight_le : ∀ M : Invariant t, height M ≤ l := by
    intro M
    exact cap (realized M)
  have hinc : ∀ {M N : Invariant t}, M < N → height M < height N := by
    intro M N hMN
    have hs := (realized M).step (show M.val < N.val from hMN) N.property
    have hlen := hle hs
    omega
  refine ⟨?_, ?_⟩
  · change WellFounded (fun M N : Invariant t => N < M)
    refine (InvImage.wf (fun M : Invariant t => l - height M) Nat.lt_wfRel.wf).mono ?_
    intro a b hab
    change b < a at hab
    change l - height a < l - height b
    have ha := hheight_le a
    have hb' := hheight_le b
    have hhi := hinc hab
    omega
  · refine (InvImage.wf height Nat.lt_wfRel.wf).mono ?_
    intro a b hab
    change height a < height b
    exact hinc (show a < b from hab)

end BMSZ.Theory.SiegelResidual
