import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralQuotient
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound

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
open RealProducts
variable {B : Flag D} {R₀ : B.Roots} {Q₀ : R₀.Lattice} {n : ℕ}

/-- All simultaneous constituents have the same generalized central character. -/
theorem central_entry (p : PairSeries X T W k) (hg : Generalized ψ X.M) :
    ∀ a ∈ k, Generalized ψ (T a).M := by
  induction p with
  | nil =>
      intro a ha
      simp at ha
  | add prev le layer stable equiv ih =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih a ha
      · rw [List.mem_singleton] at ha
        subst a
        exact central_quotient layer hg

end BMSZ.Counting.Continuation.AV.Packet
