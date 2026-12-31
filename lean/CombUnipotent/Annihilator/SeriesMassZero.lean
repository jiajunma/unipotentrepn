import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassCons
import CombUnipotent.Annihilator.SeriesMassEmpty

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Vanishing on zero and additivity on simple quotients compute every finite series. -/
theorem mass_zero
    (R : HCModule S → Ω → ℕ)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (t : Series X l) :
    ∀ x, (l.map (fun Y => R Y x)).sum = R X x := by
  induction t with
  | nil X h =>
      intro x
      rw [mass_empty]
      exact (hz X h x).symm
  | cons e s t ih =>
      intro x
      rw [mass_cons, ih x]
      exact ha _ _ _ e s x

end BMSZ.Counting.Continuation.AV.Packet
