import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixUnit
import CombUnipotent.Annihilator.SeriesSpanGroup
import CombUnipotent.Annihilator.SeriesSpanConstant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Each simple rank is constant on the supported part of a column. -/
theorem matrix_equal
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a)
    (i : L) (a : Γ) (ha : a ∈ ks i)
    (x y : Ω)
    (hx : 0 < r i x)
    (hy : 0 < r i y) :
    p a x = p a y := by
  exact span_constant ks r (span_group ks r hu hs) p hv ht i a ha x y
    ((matrix_unit r hu i x hx).trans (matrix_unit r hu i y hy).symm)

end BMSZ.Counting.Continuation.AV.Packet
