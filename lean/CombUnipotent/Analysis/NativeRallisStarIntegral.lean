import CombUnipotent.Analysis.NativeRallisStarTest

/-! # The Hermitian compact integral for a real pair of scalar inductions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {Y Z : Sections R}
    (S : ScalarSection u ψ Y) (T : ScalarSection u (reciprocal ψ) Z)

def returnChart (S : ScalarSection u ψ Y) :
    ScalarSection u (reciprocal (reciprocal ψ)) Y where
  compact := S.compact
  inj := S.inj
  full := by rw [DilationCoordinates.double_reciprocal]; exact S.full
  formula := by rw [DilationCoordinates.double_reciprocal]; exact S.formula

theorem invariant (hc : Continuous ψ)
    (hr : ∀ t, conj (u.frame.native.char (reciprocal ψ) t) =
      u.frame.native.char (reciprocal ψ) t)
    (g : R.G) (x : Y.X) (y : Z.X) :
    (∫ a, S.compact (Y.τ g x) a * conj (T.compact (Z.τ g y) a) ∂R.dk) =
      ∫ a, S.compact x a * conj (T.compact y a) ∂R.dk := by
  obtain ⟨b,t,hb⟩ := SiegelCharacter.jacobian u.frame.native hc g
  have h := Cutoff.pairing_invariant b _ _ (fun a ↦ (hb a).2)
    (S.compact x).continuous.measurable (continuous_star.comp (T.compact y).continuous).measurable
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [SiegelCharacter.compact_translate S (hb a).1 x,
    SiegelCharacter.compact_translate T (hb a).1 y,map_mul,hr]
  rfl

theorem adjoint (hc : Continuous ψ)
    (hr : ∀ t, conj (u.frame.native.char (reciprocal ψ) t) =
      u.frame.native.char (reciprocal ψ) t)
    (g : R.G) (x : Y.X) (y : Z.X) :
    (∫ a, S.compact (Y.τ g x) a * conj (T.compact y a) ∂R.dk) =
      ∫ a, S.compact x a * conj (T.compact (Z.τ g⁻¹ y) a) ∂R.dk := by
  have h : Z.τ g (Z.τ g⁻¹ y) = y := by
    change (Z.τ g * Z.τ g⁻¹) y = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  simpa only [h] using invariant S T hc hr g x (Z.τ g⁻¹ y)

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
