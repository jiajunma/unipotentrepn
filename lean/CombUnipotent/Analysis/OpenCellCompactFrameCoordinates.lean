import CombUnipotent.Analysis.OpenCellCompactFrameReal

/-! # Canonical real coordinates on a native defining space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

open Polar.Lie Classification
open OpenCell.Compact.Wallach
open scoped InnerProductSpace
namespace NativeCoordinates

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (e : S.V ≃ₗ[ℝ] Y)

def matrix (g : S.G) : Y →L[ℝ] Y :=
  let a : S.space.realGroup := S.native.defining.data.rep g
  LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp (((a.val.toLinearMap).restrictScalars ℝ).comp e.symm.toLinearMap))

theorem matrix_apply (g : S.G) (x : S.V) :
    matrix (S := S) e g (e x) = e ((S.native.defining.data.rep g).val x) := by
  change e ((S.native.defining.data.rep g).val (e.symm (e x))) = _
  rw [e.symm_apply_apply]

def action : S.G →* (Y →L[ℝ] Y) where
  toFun := matrix (S := S) e
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [matrix_apply,map_one]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change matrix e (g*h) (e x) = matrix e g (matrix e h (e x))
    rw [matrix_apply e h x,matrix_apply e (g*h) x]
    erw [matrix_apply e g,map_mul]
    rfl

def coordinates : MatrixCoordinates S (action (S := S) e) :=
  ⟨e,matrix_apply e⟩

structure Metric (S : ClassicalGroup) where
  Y : Type
  [norm : NormedAddCommGroup Y]
  [inner : InnerProductSpace ℝ Y]
  [finite : FiniteDimensional ℝ Y]
  e : S.V ≃ₗ[ℝ] Y
  metric : ∀ x y, ⟪e x,e y⟫_ℝ = (S.space.h x y).re

attribute [instance] Metric.norm Metric.inner Metric.finite

def standard (S : ClassicalGroup) : Metric S := by
  let : NormedAddCommGroup S.V := S.space.polarInner.toNormedAddCommGroup
  let : InnerProductSpace ℂ S.V := InnerProductSpace.ofCore S.space.polarInner.toCore
  let : InnerProductSpace ℝ S.V := InnerProductSpace.complexToReal
  let : FiniteDimensional ℝ S.V := FiniteDimensional.trans ℝ ℂ S.V
  refine {Y := S.V, e := LinearEquiv.refl ℝ S.V, metric := ?_}
  intro x y
  change ⟪x,y⟫_ℝ = _
  rw [real_inner_comm]
  rfl

end NativeCoordinates
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
