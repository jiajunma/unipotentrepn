import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanAgreement
import CombUnipotent.Annihilator.SeriesSpanSimple

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Rank tests agree throughout a sector spanned by the columns. -/
theorem span_compare
    (ks : L → List Γ)
    (s : Set Γ)
    (hg : columnSpan ks = basal (irrBasis Γ) s)
    (u v : Γ → ℕ)
    (he : ∀ i, ((ks i).map u).sum = ((ks i).map v).sum)
    (a : Γ) (ha : a ∈ s) :
    u a = v a := by
  have h := span_agreement ks u v he (irrBasis Γ a) (by
    rw [hg]
    exact Wall.basic (irrBasis Γ) ha)
  rw [span_simple, span_simple] at h
  exact_mod_cast h

end BMSZ.Counting.Continuation.AV.Packet
