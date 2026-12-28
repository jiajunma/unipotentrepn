import CombUnipotent.Theory.MixedBoundMatrixKernel

/-! # The entire complex support in the actual defining matrices -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (I : TwoSidedIdeal R)


theorem support_descends (y : Coordinate (PBW v).V → ℂ) (hy : y ∈ zeroes (PBW v) I) :
    functional (PBW v) I y hy ∈ (linearSymbol v).ker.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro a ha
  have h : observed (PBW v) I (X a) = 0 := by
    rw [observed_variable,principal_zero]
    refine ⟨_,?_,rfl⟩
    change ((coordinates (PBW v)).choose a).val ∈ (PBW v).V ^ 0
    rw [pow_zero]
    exact scalar_kernel v a ha
  exact (eval_X a).symm.trans (hy (X a) h)

def matrixPoint (x : End ℂ S.V) (a : Coordinate (PBW v).V) : ℂ :=
  symbol v a x

def variety : Set (End ℂ S.V) :=
  {x | x ∈ S.space.g ∧ matrixPoint v x ∈ zeroes (PBW v) I}

theorem support_image : zeroes (PBW v) I = matrixPoint v '' variety v I := by
  ext y
  constructor
  · intro hy
    have h := support_descends v I y hy
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
    obtain ⟨z,hz⟩ := h
    obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S.space.g).surjective z
    have he : matrixPoint v x.val = y := funext fun a ↦ DFunLike.congr_fun hz a
    exact ⟨x.val,⟨x.prop,he.symm ▸ hy⟩,he⟩
  rintro ⟨x,hx,rfl⟩
  exact hx.2

theorem variety_support (x : End ℂ S.V) :
    x ∈ variety v I ↔ x ∈ S.space.g ∧
      evaluation (PBW v) (matrixPoint v x) ∈
        Module.support (Poly (PBW v).V) (graded_module (PBW v) I) := by
  rw [support_iff]
  rfl

end BMSZ.Theory.MixedBound
