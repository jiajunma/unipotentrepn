import CombUnipotent.Theory.GoodOscillatorChart

/-! # Real matrix charts of the linear and metaplectic defining groups -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace
variable {S : ClassicalGroup} (a : S.CoverData)

def tangentSpace (S : ClassicalGroup) : Submodule ℝ (Mat S.V) :=
  (real S.space).map (matrices S.space).toLinearMap

include a in
theorem lifts : Exponentials S.native.represent (tangentSpace S) := by
  rintro ⟨_,X,hX,rfl⟩
  let Y : real S.space := ⟨X,hX⟩
  exact ⟨GoodDirections.axis a Y, GoodDirections.direction a Y, GoodDirections.matrix a Y⟩

def motion (X : tangentSpace S) : ℝ → S.G := (lifts a X).choose

theorem direction (X : tangentSpace S) : Direction (motion a X) :=
  (lifts a X).choose_spec.1

theorem velocity (X : tangentSpace S) :
    HasDerivAt (S.native.represent ∘ motion a X) X.val 0 := by
  rw [show S.native.represent ∘ motion a X = _ from funext (lifts a X).choose_spec.2]
  exact GoodDirections.exp_derivative (S := S) _

theorem difference_mem (g : S.G) :
    S.native.represent g - S.native.represent g⁻¹ ∈ tangentSpace S := by
  refine ⟨_,difference S.matrix (S.native.cover.proj g),?_⟩
  change matrices S.space (op S.matrix _ - op S.matrix _) = _
  rw [map_sub,← map_inv]
  rfl

include a in
theorem native_tangents : Tangents S.native.represent := by
  refine tangents S.native.represent (tangentSpace S)
    ((mat_cont S.matrix S.native.native).comp S.native.cover.cont) ?_ difference_mem (lifts a)
  refine a.finite.subset ?_
  intro g hg
  apply mat_injective S.matrix
  rw [map_one]
  exact hg

end BMSZ.Theory.GoodOscillator
