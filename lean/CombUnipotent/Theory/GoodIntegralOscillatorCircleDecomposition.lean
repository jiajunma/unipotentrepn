import CombUnipotent.Theory.GoodIntegralOscillatorCircleTorus

/-! # The determinant of the left Siegel factor for a rotated dilation -/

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

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

variable {a b : R.native.K} {z : ℂ} (ha : Scalar R.space (rep R a.val) z)
  (hz : conj z * z = 1) (t : ℝ) (hb : Scalar R.space (rep R b.val) (turn z t))

include ha hz hb in
theorem axis_block {x : R.V} (hx : x ∈ u.frame.native.X) :
    (rep R (a.val * axis u hc t * b.val⁻¹)).val x = (‖phase z t‖ : ℂ)⁻¹ • x := by
  rw [map_mul,map_inv,map_mul,axis_rep]
  exact block (SiegelFourier.frame u.frame.native hc) (grading F hc k)
    (SiegelFourier.symmetric (F := F) (k := k) hc) ha hz t hb hx

include hs hc hk hψ ha hz hb in
theorem factor : ∃ p : u.frame.native.large, a.val * axis u hc t = p.val * b.val ∧
    u.frame.native.char ψ p = ((‖phase z t‖ : ℂ)⁻¹) ^ 2 := by
  let p : u.frame.native.large :=
    ⟨a.val * axis u hc t * b.val⁻¹,(u.frame.native.parabolic _).mpr fun x hx ↦ by
      change (rep R _).val x ∈ _
      rw [axis_block hc ha hz t hb hx]
      exact Submodule.smul_mem _ _ hx⟩
  refine ⟨p, (inv_mul_cancel_right _ _).symm,?_⟩
  rw [(SiegelCharacter.boundary _ hs (Submodule.zero_mem _) hψ hc hk).1,
    ← SiegelDistribution.block_det]
  have h : (nativeFrame u.frame.native).block (keeps u.frame.native p) =
      (‖phase z t‖ : ℂ)⁻¹ • (LinearMap.id : End ℂ (nativeFrame u.frame.native).X) :=
    LinearMap.ext fun x ↦ Subtype.ext (axis_block hc ha hz t hb x.prop)
  have hdim : finrank ℂ (nativeFrame u.frame.native).X = 2 :=
    (nativeFrame u.frame.native).grade.finrank_eq.trans (grade_dim F hs hc hk k)
  rw [h,LinearMap.det_smul,LinearMap.det_id,hdim,mul_one]

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
