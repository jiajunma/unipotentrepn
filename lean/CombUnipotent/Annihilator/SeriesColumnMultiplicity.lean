import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnTotal
import CombUnipotent.Annihilator.SeriesColumnPairs
import CombUnipotent.Annihilator.SeriesColumnInequivalent
import CombUnipotent.Annihilator.SeriesColumnDisjoint
import CombUnipotent.Annihilator.SeriesColumnPartition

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

/-- The multiplicity and support conclusions for a single induced column. -/
theorem column_multiplicity (R : HCModule S → Ω → ℕ)
    (p : PairSeries X T W k)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R X x)
    (ha : ∀ x, R X x ≤ 1) :
    k.Pairwise (fun a b ↦ ¬ (T a).Equivalent (T b)) ∧ k.Pairwise (fun a b ↦ ∀ x, 0 < R (T a) x → R (T b) x = 0) ∧ ∀ x, 0 < R X x ↔ ∃ a ∈ k, 0 < R (T a) x := by
  have hu := column_total R hs ha
  exact ⟨column_inequivalent R ht hp he hu,
    column_disjoint R (column_pairs R hu), column_partition R hs⟩

end BMSZ.Counting.Continuation.AV.Packet
