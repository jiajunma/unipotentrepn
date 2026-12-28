import CombUnipotent.Theory.GoodOscillatorNative
import Mathlib.Algebra.Lie.UniversalEnveloping

/-! # The adjoint differential of the actual covered group -/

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} (a : S.CoverData)

theorem conjugate_direction {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) {d : ℝ → G} (hd : Direction d) : Direction (fun t ↦ g * d t * g⁻¹) := by
  refine ⟨(continuous_const.mul hd.cont).mul continuous_const,?_,?_⟩
  · rw [hd.zero,mul_one,mul_inv_cancel]
  intro s t
  simp only [hd.add,mul_assoc,inv_mul_cancel_left]

theorem conjugate_velocity (g : S.G) (X : tangentSpace S) :
    HasDerivAt (fun t ↦ S.native.represent (g * motion a X t * g⁻¹))
      (S.native.represent g * X.val * S.native.represent g⁻¹) 0 := by
  simp only [map_mul]
  exact ((velocity a X).const_mul _).mul_const _

include a in
theorem conjugate_mem (g : S.G) (X : tangentSpace S) :
    S.native.represent g * X.val * S.native.represent g⁻¹ ∈ tangentSpace S := by
  obtain ⟨Y,hY⟩ := GoodDirections.tangent
    (conjugate_direction g (direction a X)) (conjugate_velocity a g X)
  exact ⟨Y.val,Y.prop,hY⟩

def adjointMotion (g : S.G) (X : tangentSpace S) : tangentSpace S :=
  ⟨_,conjugate_mem a g X⟩

theorem adjoint_one (X : tangentSpace S) : adjointMotion a 1 X = X := by
  apply Subtype.ext
  simp [adjointMotion]

theorem adjoint_derivative (X Y : tangentSpace S) :
    HasDerivAt (fun t ↦ (adjointMotion a (motion a X t) Y).val)
      (X.val * Y.val - Y.val * X.val) 0 := by
  let d := motion a X
  have hi (t : ℝ) : d (-t) = (d t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← (direction a X).add,neg_add_cancel,(direction a X).zero])
  have h := (velocity a X).scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have he := ((velocity a X).mul_const Y.val).mul h
  simp only [Function.comp_def,Pi.neg_apply,show motion a X = d from rfl,
    hi,neg_zero,neg_one_smul,show d 0 = 1 from (direction a X).zero,map_one,
    mul_one,one_mul,mul_neg,← sub_eq_add_neg] at he
  exact he

include a in
theorem bracket_mem (X Y : tangentSpace S) : X.val * Y.val - Y.val * X.val ∈ tangentSpace S := by
  apply (tangentSpace S).isClosed_of_finiteDimensional.mem_of_tendsto
    (adjoint_derivative a X Y).tendsto_slope_zero
  exact Filter.Eventually.of_forall fun t ↦
    (tangentSpace S).smul_mem _ ((tangentSpace S).sub_mem
      (adjointMotion a (motion a X (0+t)) Y).prop (adjointMotion a (motion a X 0) Y).prop)

def realLie (a : S.CoverData) : LieSubalgebra ℝ (Mat S.V) where
  toSubmodule := tangentSpace S
  lie_mem' {x y} hx hy := bracket_mem a ⟨x,hx⟩ ⟨y,hy⟩

def commutator (X Y : tangentSpace S) : tangentSpace S := ⟨_,bracket_mem a X Y⟩

theorem adjoint_derivative_in (X Y : tangentSpace S) :
    HasDerivAt (fun t ↦ adjointMotion a (motion a X t) Y) (commutator a X Y) 0 := by
  obtain ⟨p,hp⟩ := Cayley.projection (tangentSpace S)
  have h := p.hasFDerivAt.comp_hasDerivAt (0:ℝ) (adjoint_derivative a X Y)
  rw [show X.val * Y.val - Y.val * X.val = (commutator a X Y).val from rfl] at h
  simpa only [Function.comp_def,hp] using! h

end BMSZ.Theory.GoodOscillator
