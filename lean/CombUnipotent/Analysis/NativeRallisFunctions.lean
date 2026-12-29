import CombUnipotent.Analysis.NativeRallisAllSeries

/-!
# Lemma 6.7 directly on sections as functions

The estimate extends to continuous sections. Smooth functions with
the same parabolic law are a special case.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit RootDensity BMSZ.Analysis.Positive
open MeasureTheory QuotientDual Topology
open OpenCell OpenCell.Compact OpenCell.Compact.Wallach OpenCell.Induction
open BMSZ.Analysis.Polar.Lie
open scoped Classical ENNReal
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace SplitPlane
open NativePlane
variable {R : ClassicalGroup} (D : SiegelSeed.Frame R.space)
open Diagonal.Forms

variable (P : SiegelLength.Plane R)

def transforms (χ : P.P →* ℂ) (f : R.G → ℂ) : Prop :=
  ∀ (t : P.P) (g : R.G), f (t.val * g) =
    ((‖P.det t‖ ^ power R.sig : ℝ) : ℂ) * χ t * f g

def onCompact (f : C(R.G,ℂ)) : C(R.native.K,ℂ) :=
  ⟨fun k ↦ f k, f.continuous.comp continuous_subtypeVal⟩

theorem evaluation_transforms {χ δ : P.P →* ℂ} {L : Sections R}
    (S : P.Series χ δ L) (x : L.X) :
    transforms P χ (evaluate S x) := by
  intro t g
  have h := section_pk S (L.τ g x) t 1
  rw [translate_one S x g 1,Subgroup.coe_one,one_mul,mul_one] at h
  unfold evaluate at *
  rw [map_mul]
  exact h

theorem lemma_6_7_functions (hs : SiegelSeed.Split R.space) (ν : ℝ) :
    ∃ Ψ : Coord R.sig.rank → ℝ,
      IsBounded R.sig.kind.mult (R.sig.kind.mult - 2 * |ν| - R.sig.dim / (2 : ℝ))
        R.native.profile Ψ ∧ (∀ g, 0 < Ψ (R.native.coord g)) ∧
      ∀ (P : SiegelLength.Plane R) (χ : P.P →* ℂ), Continuous χ → exponentOn P χ ν →
        ∀ (f f' : C(R.G,ℂ)), transforms P χ f → transforms P (reciprocal χ) f' →
          ∀ g : R.G, ‖∫ k : R.native.K, f (k.val * g) * f' k.val ∂R.dk‖ ≤
            Ψ (R.native.coord g) * ‖onCompact f‖ * ‖onCompact f'‖ := by
  obtain ⟨D⟩ := SiegelSeed.split_iff_frame.mp hs
  refine ⟨averageMajorant R ν,mean_bounded R ν (rank D),average_pos ν,?_⟩
  intro P χ _ e f f' h _ g
  exact compact_coefficient P e (f := ⇑f) (x := onCompact f)
    (fun t k ↦ h t k) g (onCompact f')

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
