import CombUnipotent.Howe.PrescribedPair

/-!
# The Hilbert coefficient used in every matrix test

The two maps give the prescribed bilinear pairing on the nose.
In particular the matrix coefficients and growth bound used by
the next theta lift can be written in this Hilbert space.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

def realized (j : E →L[ℂ] Q) (v : V →L⋆[ℂ] Q) : Pairing E V :=
  let L : V →ₗ[ℂ] Q →ₗ[ℂ] ℂ := (innerₛₗ ℂ).comp v.toLinearMap
  L.flip.comp j.toLinearMap

omit [IsUniformAddGroup E] [IsUniformAddGroup V] [CompleteSpace Q] in
theorem realized_apply (v : V →L⋆[ℂ] Q) (x : E) (y : V) :
    realized j v x y = ⟪v y,j x⟫_ℂ := rfl

theorem realized_eq : realized j (dual b hi hd hc) = B := by
  ext x y
  exact (form b hi hd hc x y).symm

theorem realized_coefficient (g : A.G) (x : E) (y : V) :
    B (π g x) y = ⟪dual b hi hd hc y,j (π g x)⟫_ℂ := form b hi hd hc _ _

theorem realized_bounded (μ : ℝ) :
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π
        (realized j (dual b hi hd hc)) ↔
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B := by
  rw [realized_eq]

end BMSZ.Howe.Prescribed
