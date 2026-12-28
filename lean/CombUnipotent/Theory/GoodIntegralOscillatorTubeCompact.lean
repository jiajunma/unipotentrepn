import CombUnipotent.Theory.GoodIntegralOscillatorTubeLift

/-! # Deriving the compact graph action from the two Gram identities -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
variable {E : SiegelGraph.Frame u (Point (Fin n))}

namespace Picture.Adapted
variable {D : Picture B n} (H : D.Adapted) (h : Standard H.toFrame)

theorem translate_block (T : R.V →ₗ[ℂ] Vec n) (M : MatrixSpace n) {a : R.native.K}
    (ha : ∀ v, T ((rep R a.val).val v) = M *ᵥ T v) (x : R.native.K) :
    H.block T (x*a⁻¹).val = M * H.block T x.val := by
  change H.block T (x.val * a.val⁻¹) = _
  apply Matrix.ext
  intro r j
  simp only [H.toFrame.entry,mul_inv_rev,inv_inv,map_mul,Matrix.mul_apply]
  exact congrFun (ha _) r

include h

theorem congruences : D.Congruences := by
  intro M hu
  obtain ⟨a,ha⟩ := h.lift M hu
  have he : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have hT (v) : H.top ((rep R a.val).val v) = Mᵀ *ᵥ H.top v := by
    rw [ha,h.first]
  have hB (v) : H.bottom ((rep R a.val).val v) = Mᴴ *ᵥ H.bottom v := by
    rw [ha,h.second]
  refine ⟨a⁻¹,fun x ↦ ?_⟩
  have hy : H.block H.top (x*a⁻¹).val =
      Mᵀ * D.coords x * M * H.block H.bottom (x*a⁻¹).val := by
    rw [H.translate_block _ _ hT,H.translate_block _ _ hB,H.quotient]
    simp only [mul_assoc,← mul_assoc M Mᴴ,he,one_mul]
  rw [← H.upper (x*a⁻¹),move,mul_one,hy,mul_assoc,
    Matrix.mul_nonsing_inv _ (H.invertible (x*a⁻¹)),mul_one]

end Picture.Adapted
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
