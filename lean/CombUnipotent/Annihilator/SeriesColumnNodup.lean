import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnInequivalent
import CombUnipotent.Annihilator.SeriesPairRefl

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

/-- A rank one bound excludes repeated labels. -/
theorem column_nodup (R : HCModule S → Ω → ℕ)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (hu : ∀ x, ((k.map T).map (fun Y => R Y x)).sum ≤ 1) :
    k.Nodup := by
  unfold List.Nodup
  refine List.Pairwise.imp ?_ (column_inequivalent R ht hp he hu)
  intro a b hab hab_eq
  subst b
  exact hab (series_refl (T a))

end BMSZ.Counting.Continuation.AV.Packet
