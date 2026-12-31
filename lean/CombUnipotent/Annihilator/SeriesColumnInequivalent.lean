import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnPairs
import CombUnipotent.Annihilator.SeriesRankUnit

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}

/-- There are no repeated simple factors up to equivalence in one column. -/
theorem column_inequivalent (R : HCModule S → Ω → ℕ)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (hu : ∀ x, ((k.map T).map (fun Y => R Y x)).sum ≤ 1) :
    k.Pairwise (fun a b ↦ ¬ (T a).Equivalent (T b)) := by
  revert hu
  revert ht
  induction k with
  | nil =>
      intro ht hu
      simp
  | cons a k ih =>
      intro ht hu
      have hta : Member I Z χ (T a) := ht a (by simp)
      have hpair := column_pairs R hu
      have hhead := (List.pairwise_cons.mp hpair).1
      rw [List.pairwise_cons]
      constructor
      · intro b hb e
        have htb : Member I Z χ (T b) :=
          ht b (List.mem_cons_of_mem a hb)
        exact count_unit R hta htb hp he e (hhead b hb)
      · apply ih
        · intro b hb
          exact ht b (List.mem_cons_of_mem a hb)
        · intro x
          have hux := hu x
          simp only [List.map_cons, List.sum_cons] at hux
          exact (Nat.le_add_left _ _).trans hux

end BMSZ.Counting.Continuation.AV.Packet
