import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerNil
import CombUnipotent.Annihilator.SeriesLayerEquivalence
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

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

/-- A filtration indexed by one occurrence already identifies its ambient pair. -/
theorem layer_short (p : PairSeries X T W k)
    (hw : W = ⊤)
    (he : k = [j]) :
    X.Equivalent (T j) := by
  cases p with
  | nil => simp at he
  | @add U' V' L' i' prev _le layer stable equiv =>
    have hl : L' = [] := by
      have h := congrArg List.length he
      rw [List.length_append] at h
      simpa using h
    subst L'
    have hij : i' = j := by simpa using he
    subst i'
    have hU : U' = ⊥ := layer_nil prev rfl
    subst U'
    subst hw
    exact layer_equivalence layer stable equiv

end BMSZ.Counting.Continuation.AV.Packet
