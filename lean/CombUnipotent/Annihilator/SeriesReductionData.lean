import CombUnipotent.Annihilator.RealCategory
import CombUnipotent.Annihilator.PairSeries

/-! # The columns of the reduction matrix for simple pairs

Fix labels for all simple pairs. Take an arbitrary composition series in
each ambient module. The Jordan–Hölder property in the finite real block
hypothesis will identify the column with that of any other such series.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {Γ : Type}

/-- A chosen list of labels of successive simple layers, with repetitions. -/
def reductionList (M : RealLabels S Γ) (hf : FiniteReal M) (X : HCModule S) : List Γ :=
  (hf.1 X).choose

/-- The column records multiplicities in the global simple basis. -/
def reductionColumn (M : RealLabels S Γ) (hf : FiniteReal M) (X : HCModule S) : KGroup Γ :=
  classOf (reductionList M hf X)

/-- A label occurs as a layer in a filtration of the specified pair. -/
def reductionOccurs (M : RealLabels S Γ) (X : HCModule S) (a : Γ) : Prop :=
  ∃ k : List Γ, PairSeries X M.obj ⊤ k ∧ a ∈ k

end BMSZ.Counting.Continuation.AV.Packet
