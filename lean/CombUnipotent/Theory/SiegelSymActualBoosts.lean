import CombUnipotent.Theory.SiegelSymActualExtract

/-! # Recovering the raising operators from actual smooth derivatives -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)
open GoodIntegral
open SiegelSymmetric (Slot)
open Fischer.Variation (rate chain rate_combine)
open MvPolynomial
open SiegelSymCasimir (edge quadratic direction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


namespace Adapted
variable {D : Picture B n} (E : Adapted D)

theorem boosts (S : Standard E.toFrame) (C : R.CoverData)
    (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) {α d : ℕ} (hδ : D.δ = delta R)
    (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α)
    (hn : n + 1 = xs.sum) (hd : 2*d = xs.sum + α) : D.Boosts d := by
  intro b a i p _
  obtain ⟨v,hv,ev⟩ := E.hit b a (c := 1) (E.realize S C i _) hs hr hψ hδ h p
  obtain ⟨w,hw,ew⟩ := E.hit b a (c := I) (E.realize S C i _) hs hr hψ hδ h p
  have he : v + I • w = -D.embed b a (direction (offset n d b) a i p) := by
    apply B.inj
    apply ContinuousMap.ext
    intro x
    rw [map_add,map_smul,map_neg,add_apply,smul_apply,_root_.neg_apply,smul_eq_mul,ev,ew,
      mul_left_comm I,← mul_add,extract D b a x i hn hd,D.evaluate,mul_neg]
    rfl
  have hvw := Submodule.add_mem _ hv (Submodule.smul_mem _ I hw)
  rw [he] at hvw
  exact (Submodule.neg_mem_iff _).mp hvw

end Adapted

end BMSZ.Theory.SiegelSymGeometry
