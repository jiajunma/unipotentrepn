import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixLabels
import CombUnipotent.Annihilator.SeriesMatrixFactor
import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks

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

/-- The single layer provides a label in the global enumeration. -/
theorem matrix_represent [Finite L]
    (M : RealLabels S Γ)
    (ks : L → List Γ)
    (hk : ∀ i a, a ∈ ks i → InBlock I Z χ (M.obj a))
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (h : ListBound I Z χ (Nat.card L))
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ R (M.obj a) x)).sum = R (f i) x)
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (hu : ∀ i x, R (f i) x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < R (f i) x ↔ 0 < R (f j) x)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x)
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i)) :
    ∀ i, ∃ a, ks i = [a] ∧ (f i).Equivalent (M.obj a) := by
  have h1 := matrix_labels M ks hk hi h f R hv ho hu hs hp
  intro i
  obtain ⟨a, e⟩ := h1 i
  have ha : a ∈ ks i := by simp [e]
  exact ⟨a, e, matrix_factor M f ks hl h1 i a ha⟩

end BMSZ.Counting.Continuation.AV.Packet
