import CombUnipotent.Annihilator.PairSeries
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

/-- The generalized central character descends along a stable layer. -/
theorem central_quotient (q : Wall.Factor X.M Y.M W W')
    (hg : Generalized ψ X.M) : Generalized ψ Y.M := by
  intro v
  obtain ⟨u, hu⟩ := q.surj v
  obtain ⟨n, hn, H⟩ := hg u.val
  refine ⟨n, hn, ?_⟩
  intro l hl he
  rw [← hu, ← q.action (l.map Subtype.val).prod u]
  have hzero : (⟨X.M.d (l.map Subtype.val).prod u.val,
      q.stable (l.map Subtype.val).prod u⟩ : W') = 0 := by
    apply Subtype.ext
    exact H l hl he
  rw [hzero, map_zero]

end BMSZ.Counting.Continuation.AV.Packet
