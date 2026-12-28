import CombUnipotent.Theory.SiegelSymAmplitudeGraph

/-! # Actual first derivatives in the orthogonal source rows -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


def response (k : ℕ) (m : ℤ) (i : Fin n) (c : ℂ) (Z : Slot (Fin n) → ℂ)
    (p : Polynomials n) :=
  slope k m (conj c * Z (i,i)) * eval Z p + rate Z (shift i c Z) p

namespace Adapted
variable {D : Picture B n} (E : Adapted D) (b : Bool) (a : ℤ)
  {i : Fin n} {c : ℂ} (g : E.Blocks i (Tube.star b c))
  (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
  (hψ : u.frame.native.Natural ψ) {α : ℕ} (hδ : D.δ = delta R)
  (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α)

include hs hr hψ hδ h

theorem value (p : Polynomials n) (x : R.native.K) :
    HasDerivAt (fun t ↦ B.compact (L.τ (g.path t) (D.embed b a p)) x)
      (line D b a x * response xs.sum (exponent α b a) i c (D.point b x) p) 0 := by
  have ht := (E.derivative b a x g hs hr hψ hδ h).fun_mul (E.polynomial b x g p)
  rw [g.direction.zero,E.initial,amplitude_one,one_mul] at ht
  simp_rw [E.moving b x]
  exact ht.const_mul _

include g in
theorem hit (p : Polynomials n) :
    ∃ w ∈ SiegelBarrier.first L (ℂ ∙ D.embed b a p), ∀ x,
      B.compact w x = line D b a x *
        response xs.sum (exponent α b a) i c (D.point b x) p := by
  obtain ⟨d⟩ := Directional.native_multiplication u
  obtain ⟨w,hw⟩ := Directional.induced_first B d hψ.continuous _ g.direction (D.embed b a p)
  refine ⟨w,Submodule.subset_span ⟨_,Submodule.mem_span_singleton_self _,g.path,
    g.direction.zero,g.direction.cont,hw⟩,fun x ↦ ?_⟩
  exact (hw ((ContinuousMap.evalCLM ℂ x).comp B.compact)).unique
    (E.value b a g hs hr hψ hδ h p x)

end Adapted

end BMSZ.Theory.SiegelSymGeometry
