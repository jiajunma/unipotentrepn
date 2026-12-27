import CombUnipotent.Analysis.OpenCellCompactWittClassicalLarge

/-! # Complex subspace of the ambient plane in the orthogonal-sum coordinates -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
def enc (C₀ : MatrixCoordinates R T) : R.V ≃ₗ[ℝ] WithLp 2 (D × D') :=
  C₀.e.trans (WithLp.linearEquiv 2 ℝ _).symm

theorem enc_generator (i x) :
    (enc C₀) (MatrixCoordinates.generator R i x) =
      p.forms.aux (i,false) ((enc C₀) x) := by
  apply WithLp.ofLp_injective
  exact (p.generators i x).symm

theorem enc_stable (i x) (hx : (enc C₀) x ∈ (hilbertPlane p.Y).range) :
    (enc C₀) (MatrixCoordinates.generator R i x) ∈ (hilbertPlane p.Y).range := by
  rw [p.enc_generator]
  exact p.forms.plane_stable (i,false) _ hx

/-- The complex plane in the defining module, with its native complex structure. -/
def X : Submodule ℂ R.V where
  carrier := {x | (enc C₀) x ∈ (hilbertPlane p.Y).range}
  zero_mem' := by
    change enc C₀ 0 ∈ (hilbertPlane p.Y).range
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    change (enc C₀) (x+y) ∈ (hilbertPlane p.Y).range
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro a x hx
    change (enc C₀) x ∈ (hilbertPlane p.Y).range at hx
    have hi : (enc C₀) (Complex.I • x) ∈ (hilbertPlane p.Y).range := p.enc_stable false x hx
    change (enc C₀) (a • x) ∈ (hilbertPlane p.Y).range
    rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
      map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hi)

def E : p.X ≃ₗ[ℝ] ↥(hilbertPlane p.Y).range where
  toFun x := ⟨(enc C₀) x,x.prop⟩
  invFun x := ⟨(enc C₀).symm x,by
    change (enc C₀) ((enc C₀).symm x.val) ∈ (hilbertPlane p.Y).range
    rw [LinearEquiv.apply_symm_apply]
    exact x.prop⟩
  left_inv x := Subtype.ext ((enc C₀).symm_apply_apply _)
  right_inv x := Subtype.ext ((enc C₀).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add (enc C₀) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (enc C₀) a x.val)

def J : p.X →ₗ⋆[ℂ] p.X where
  toFun x := ⟨R.space.J x,p.enc_stable true x.val x.prop⟩
  map_add' x y := Subtype.ext (map_add R.space.J x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ R.space.J a x.val)

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
