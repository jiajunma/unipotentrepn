import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # Compact determinant powers in every quaternionic orthogonal rank -/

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

def det (R : ClassicalGroup) : R.native.K →* ℂ := R.native.gradeCharacter

theorem continuous (R : ClassicalGroup) : Continuous (det R) :=
  R.native.continuous_gradeDet.comp continuous_subtypeVal

theorem unitary (a : R.native.K) : ‖det R a‖ = 1 :=
  ClassicalRoots.Native.Extension.compact_norm _ (continuous R) a

include hc in
theorem trivial {a : R.native.K} (ha : a.val ∈ u.frame.native.large) : det R a = 1 := by
  let p : u.frame.native.large := ⟨a.val,ha⟩
  have hd : det R a = SiegelCharacter.determinant u.frame.native p :=
    ((nativeFrame u.frame.native).det (keeps u.frame.native p) a.prop).trans
      (SiegelDistribution.block_det _ p)
  have hp : (‖det R a‖ : ℂ) = det R a := by
    rw [hd]
    exact u.frame.native.siegel.quaternionic_det u.frame.native.paper
      (u.frame.native.quaternionic (.inl hc)) _ (u.frame.native.siegel.topUnit p).isUnit
  rw [← hp,unitary,Complex.ofReal_one]

include hc hψ in
theorem modes (m : ℤ) : ∃ x, Circle.mode B m x := by
  let χ := det R
  let f : C(R.native.K,ℂ) := ⟨_,SiegelFourier.cont χ (continuous R) m⟩
  have hf : f ∈ Set.range B.compact := by
    refine (B.full f).mpr ⟨SiegelFourier.smooth χ (continuous R) m,fun b a ↦ ?_⟩
    have he : χ b.val = 1 := trivial hc (u := u) (a := b.val) b.prop
    rw [SiegelFourier.inducing hc hψ,one_mul]
    change χ (b.val * a) ^ m = χ a ^ m
    rw [map_mul,he,one_mul]
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,fun a ↦ DFunLike.congr_fun hx a⟩

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
