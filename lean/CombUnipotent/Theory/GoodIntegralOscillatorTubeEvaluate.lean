import CombUnipotent.Theory.GoodIntegralOscillatorTubeVolume

/-! # Compact values, phase and quotient from the actual parabolic factorization -/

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
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

open SiegelGraph.Model

theorem normalization (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ) : Normalized B n := by
  intro t
  have he : (xs.sum:ℝ) / 2 = n := by
    rw [hr,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [SiegelCharacter.quaternion_char _ hs (Submodule.zero_mem _) hψ (.inl hc),he,
    Real.rpow_natCast]
  rfl

theorem evaluate (hc : s = .Cstar) (hn : Normalized B n) (x : R.native.K) (g : R.G) :
    ∃ y : R.native.K,
      E.move E.top x g * (E.move E.bottom x g)⁻¹ = D.coords y ∧
      Quat.det R y = Quat.det R x *
        ((‖(E.move E.bottom x g).det‖:ℂ) / (E.move E.bottom x g).det) ∧
      ∀ v, B.compact (L.τ g v) x =
        (‖(E.move E.bottom x g).det‖:ℂ)⁻¹ ^ n * B.compact v y := by
  obtain ⟨p,y,he⟩ := u.frame.native.decompose (x.val * g)
  change x.val * g = p.val * y.val at he
  refine ⟨y,?_,E.phase he hc,fun v ↦ ?_⟩
  · rw [E.ratio he,mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (E.nonzero he)),mul_one]
  have hz : (‖(E.move E.bottom x g).det‖:ℂ)⁻¹ ^ n = u.frame.native.char ψ p := by
    rw [← Complex.ofReal_inv,inv_eq_of_mul_eq_one_right (E.reciprocal he),
      ← Complex.ofReal_pow,hn]
    rfl
  rw [hz,← B.formula v p y,← B.translate]
  change B.compact (L.τ x.val (L.τ g v)) 1 = B.compact (L.τ (p.val * y.val) v) 1
  rw [← he,map_mul]
  rfl

end Adapted
end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
