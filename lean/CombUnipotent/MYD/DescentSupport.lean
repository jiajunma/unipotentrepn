import CombUnipotent.MYD.FibreSpan
import CombUnipotent.Orbit.SignedRecognition

/-! # The signature set of (11.24)

The image is taken after collecting all coefficients of the integral
marked cycle. Its elements have integral coordinates, allowing subtraction
of a unit even at the boundary of the nonnegative quadrant.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical

/-- Signature of the signed diagram with its first multiplicity pair removed. -/
def descentSignAt (x : MarkedPoint) : ℤ × ℤ :=
  intPair (sig (Classical.choose (forgetPoint x).property).tail)

theorem descentSignAt_marked (X : ILS) :
    descentSignAt X.marked = intPair (sig X.unmark.tail) := by
  unfold descentSignAt
  have he : point (Classical.choose (forgetPoint X.marked).property) = point X.unmark :=
    (Subtype.ext (Classical.choose_spec (forgetPoint X.marked).property)).trans (forgetPoint_eq X)
  rw [(fc_sig_congr (point_tail he)).2]

theorem descentSignAt_eq (X : ILS) : descentSignAt X.marked = ILS.sign X.tail := by
  rw [descentSignAt_marked, unmark_sig]
  cases X <;> rfl

/-- Signatures of the naive descents of the support of (11.24). -/
def descentSigns (v : MarkedCycle) : Finset (ℤ × ℤ) := v.support.image descentSignAt

theorem mem_descentSigns {v : MarkedCycle} {z : ℤ × ℤ} :
    z ∈ descentSigns v ↔ ∃ x ∈ v.support, descentSignAt x = z :=
  Finset.mem_image

theorem descentSigns_empty (v : MarkedCycle) : descentSigns v = ∅ ↔ v = 0 := by
  simp [descentSigns]

theorem descentSigns_singleton {v : MarkedCycle} {z : ℤ × ℤ} (hv : v ≠ 0)
    (h : ∀ x ∈ v.support, descentSignAt x = z) : descentSigns v = {z} := by
  ext a
  rw [mem_descentSigns, Finset.mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h x hx
  · rintro rfl
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hv
    exact ⟨x,hx,h x hx⟩

theorem descentSigns_generator (E : ILS) :
    descentSigns (generator E) = {intPair (sig E.unmark.tail)} := by
  simp [descentSigns,generator,descentSignAt_marked]

end BMSZ.Orbit.MYD
