import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # Grading rotations with arbitrary fixed quaternionic dimension -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) {r : ℕ} (hr : xs.sum = 2 * r)
  (hψ : u.frame.native.Natural ψ)

include F k hc hs

theorem dimension : R.space.gradingSignature.1 = xs.sum := by
  have hv : (0 : _root_.ILS.MarkedCycle) ∈ Orbit.MYD.fibreSpan s.dual
      (DualPart.momentDescent xs (q.1+q.2)) q := Submodule.zero_mem _
  have h := F.split hs hv k
  have e := h.ambient
  rw [ActualMargins.half,(F.kind k).trans hc] at e
  change A.sig.dim + _ = (F.S k).sig.dim at e
  rw [R.native.matched.signature]
  change R.sig.p = _
  rw [(F.d k).signature.left,h.left,← add_assoc,add_comm A.sig.q]
  exact e.trans (SiegelVacuum.size hs k F)

theorem compact {z : ℂ} (hz : conj z * z = 1) :
    ∃ a : R.native.K, Scalar R.space (rep R a.val) z ∧ SiegelRankOne.det R a = z ^ xs.sum := by
  obtain ⟨b,hb,hs'⟩ := rotation (grading F hc k) hz
  obtain ⟨a,rfl⟩ := R.onto b
  refine ⟨⟨a,hb⟩,hs',?_⟩
  exact (determinant hb hs').trans (congrArg (z ^ ·) (dimension (F := F) (k := k) hs hc))

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
