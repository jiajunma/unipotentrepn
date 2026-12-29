import CombUnipotent.Analysis.NativeRallisCompactCoefficient
import CombUnipotent.Analysis.NativeRallisMeanBound

/-!
# Lemma 6.7 for all split Siegel series

Only the prescribed exponent enters the majorant. The section bound is
uniform in the choice of plane, compact realization and vector.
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

variable {P : SiegelLength.Plane R} {χ δ : P.P →* ℂ} {ν : ℝ} {L : Sections R}

def evaluate (S : P.Series χ δ L) (x : L.X) (g : R.G) : ℂ :=
  S.compact (L.τ g x) 1

theorem section_pk (S : P.Series χ δ L) (x : L.X) :
    fromCompact P χ (evaluate S x) (S.compact x) := by
  intro t k
  exact (S.formula x t k).trans (by rw [S.normalized])

theorem translate_one (S : P.Series χ δ L) (x : L.X) (g : R.G) (k : R.native.K) :
    S.compact (L.τ g x) k = evaluate S x (k.val * g) := by
  have h := S.formula (L.τ g x) 1 k
  simp only [Subgroup.coe_one,one_mul,Subgroup.subtype_apply,map_one,one_mul] at h
  unfold evaluate
  rw [map_mul]
  exact h.symm

theorem all_sections (e : exponentOn P χ ν) (S : P.Series χ δ L)
    (g : R.G) (x : L.X) (y : C(R.native.K,ℂ)) :
    ‖Cutoff.pairing R.dk (S.compact (L.τ g x)) y‖ ≤
      averageMajorant R ν (R.native.coord g) * ‖S.compact x‖ * ‖y‖ := by
  rw [show (S.compact (L.τ g x) : R.native.K → ℂ) =
    (fun k ↦ evaluate S x (k.val * g)) from funext (translate_one S x g)]
  exact compact_coefficient P e (section_pk S x) g y

theorem lemma_6_7_split (hs : SiegelSeed.Split R.space) (ν : ℝ) :
    ∃ Ψ : Coord R.sig.rank → ℝ,
      IsBounded R.sig.kind.mult (R.sig.kind.mult - 2 * |ν| - R.sig.dim / (2 : ℝ))
        R.native.profile Ψ ∧ (∀ g, 0 < Ψ (R.native.coord g)) ∧
      ∀ (P : SiegelLength.Plane R) (χ : P.P →* ℂ), Continuous χ → exponentOn P χ ν →
        ∀ {δ δ' : P.P →* ℂ} {L L' : Sections R}
          (S : P.Series χ δ L) (T : P.Series (reciprocal χ) δ' L')
          (g : R.G) (x : L.X) (y : L'.X),
          ‖Cutoff.pairing R.dk (S.compact (L.τ g x)) (T.compact y)‖ ≤
            Ψ (R.native.coord g) * ‖S.compact x‖ * ‖T.compact y‖ := by
  obtain ⟨D⟩ := SiegelSeed.split_iff_frame.mp hs
  refine ⟨averageMajorant R ν,mean_bounded R ν (rank D),average_pos ν,?_⟩
  intro P χ _ e δ δ' L L' S T g x y
  exact all_sections e S g x (T.compact y)

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
