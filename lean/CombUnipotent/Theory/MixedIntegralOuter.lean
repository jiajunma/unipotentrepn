import CombUnipotent.Theory.MixedIntegralMetric

/-! # The compact integral of the two specified metrics on the smooth tensor -/

noncomputable section

namespace BMSZ.Theory
open Orbit Analysis.Positive
open scoped Classical ComplexConjugate

open MeasureTheory
open Analysis (CompletedTensor pureTensor)
open InducedUnitary
open scoped InnerProductSpace

namespace MixedIntegral

variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]
  {X : Action G} {Y : Action H} {Z : Action J}

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K]
  [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasureOnCompacts dk]
  [dk.IsOpenPosMeasure] (P : Picture dk (tensor X Y) Z)
  (A : Metric X) (B : Metric Y) (hs : Z.Simple) {k : K}
  (atPoint : ∀ (x : X.V) (y : Y.V), ∃ z : Z.V, P.eval k z = pureTensor x y)

omit [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk]
  [dk.IsOpenPosMeasure] in
include atPoint hs in
theorem detects {v : Z.V} (h : v ≠ 0) :
    ∃ t, (A.product B).embed (P.eval t v) ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := nonzero_pure (P.nontrivial hs.1)
  obtain ⟨z,hz⟩ := atPoint x y
  apply P.detects (A.product B) hs (u := z) (k := k) _ h
  rw [hz]
  apply A.hilbert.product_pure B.hilbert
  · apply A.nonzero
    rintro rfl
    exact hxy (by simp [pureTensor])
  · apply B.nonzero
    rintro rfl
    exact hxy (by simp [pureTensor])

/-- One compact integral even if the map from the completed
projective tensor product to the Hilbert tensor product has a kernel. -/
def outer : Metric Z where
  form := P.form (A.product B).form (A.product B).continuous_form dk
  continuous := P.continuous_form _ (A.product B).continuous_form _
  invariant := P.invariant (A.product B).continuous_form (A.product B).form_invariant
  positive := by
    intro x _ hx
    obtain ⟨t,ht⟩ := detects P A B hs atPoint hx
    rw [one_mul,Restriction.value]
    simp only [HilbertMap.val]
    have hc : Continuous (fun k ↦ ‖(A.product B).embed (P.eval k x)‖ ^ 2) :=
      (P.project (A.product B) x).continuous.norm.pow 2
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
      (x := t) (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))

theorem integral (v w : Z.V) :
    Integrable (fun t ↦ (A.product B).form.B (P.eval t v) (P.eval t w)) dk ∧
    (outer P A B hs atPoint).form.B v w =
      ∫ t, (A.product B).form.B (P.eval t v) (P.eval t w) ∂dk :=
  ⟨P.integrable _ (A.product B).continuous_form dk v w,rfl⟩

end MixedIntegral

end BMSZ.Theory
