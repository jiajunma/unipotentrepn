import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairNontrivial

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Simplicity is invariant under equivalence for the full compact group. -/
theorem series_simple (e : HCModule.Equivalent X Y) (h : Y.Simple) : X.Simple := by
  rcases e with ⟨f, h1, h2⟩
  refine ⟨series_nontrivial (X := X) (Y := Y) f.toLinearMap f.surjective h.1, ?_⟩
  intro W hW1 hW2
  have hWmap1 : ∀ r, ∀ v ∈ W.map f.toLinearMap,
      Y.M.d r v ∈ W.map f.toLinearMap := by
    intro r v hv
    rcases Submodule.mem_map.mp hv with ⟨w, hw, hwv⟩
    have hwv' : f w = v := hwv
    apply Submodule.mem_map.mpr
    refine ⟨X.M.d r w, hW1 r w hw, ?_⟩
    change f (X.M.d r w) = Y.M.d r v
    rw [h1 r w, hwv']
  have hWmap2 : ∀ k, ∀ v ∈ W.map f.toLinearMap,
      Y.action k v ∈ W.map f.toLinearMap := by
    intro k v hv
    rcases Submodule.mem_map.mp hv with ⟨w, hw, hwv⟩
    have hwv' : f w = v := hwv
    apply Submodule.mem_map.mpr
    refine ⟨X.action k w, hW2 k w hw, ?_⟩
    change f (X.action k w) = Y.action k v
    rw [h2 k w, hwv']
  rcases h.2 (W.map f.toLinearMap) hWmap1 hWmap2 with hbot | htop
  · left
    apply le_antisymm
    · intro v hv
      have hfv : f v ∈ W.map f.toLinearMap :=
        Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      rw [hbot] at hfv
      have hfv0 : f v = 0 := by simpa using hfv
      have hv0 : v = 0 := by
        apply f.injective
        simpa using hfv0
      simpa using hv0
    · exact bot_le
  · right
    apply le_antisymm
    · exact le_top
    · intro v _
      have hfv : f v ∈ W.map f.toLinearMap := by
        rw [htop]
        exact Submodule.mem_top
      rcases Submodule.mem_map.mp hfv with ⟨w, hw, hwv⟩
      have hwv' : f w = f v := hwv
      have hwv'' : w = v := f.injective hwv'
      rw [← hwv'']
      exact hw

end BMSZ.Counting.Continuation.AV.Packet
