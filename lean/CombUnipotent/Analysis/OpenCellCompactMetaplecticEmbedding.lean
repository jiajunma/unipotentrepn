import CombUnipotent.Analysis.OpenCellCompactWalMajorant

/-! # Complex linearity and the grading on a middle summand -/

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
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- An isometric inclusion of defining spaces, preserving both
the form and its auxiliary complex and real structures. -/
structure NativeMiddle where
  j : D →ₗᵢ[ℝ] D'
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  pair : ∀ x y, C'.realForm (j x) (j y) = C.realForm x y
  middle_op : ∀ i x, C'.basic i (j x) = j (C.basic i x)
  same : U.space.d = A.space.d

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum

theorem middle (x : D) : C'.rotate (p.j x) = p.j (C.rotate x) := by
  have he : ⟪C'.rotate (p.j x),p.j (C.rotate x)⟫_ℝ = ⟪x,x⟫_ℝ :=
    (p.pair (C.rotate x) x).trans (C.rotate_metric p.metric₁ x x)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,C'.rotate_metric p.metric₂,he,
    real_inner_comm (C'.rotate (p.j x)) (p.j (C.rotate x)),he,
    p.j.inner_map_map,p.j.inner_map_map,C.rotate_metric p.metric₁]
  ring

structure Acts (g : A.G) (u : U.G) : Prop where
  action : ∀ x, B₀ u (p.j x) = p.j (A₀ g x)
  split : ∀ v, (∀ x, ⟪v,p.j x⟫_ℝ = 0) → B₀ u v = v

def intoMiddle : A.V →ₗ[ℂ] U.V :=
  let a := C'.e.symm.toLinearMap.comp (p.j.toLinearMap.comp C.e.toLinearMap)
  have h (x : A.V) : a (Complex.I • x) = Complex.I • a x := by
    apply C'.e.injective
    have e (x) : C'.e (a x) = p.j (C.e x) := C'.e.apply_symm_apply _
    rw [e,← show C'.basic false (C'.e (a x)) = C'.e (Complex.I • a x) from C'.basic_apply false _,
      e,p.middle_op,C.basic_apply]
    rfl
  have he (c : ℂ) (x : A.V) : a (c • x) = c • a x := by
    rw [← Complex.re_add_im c,add_smul,mul_smul,add_smul,mul_smul]
    simp only [Complex.coe_smul,map_add,map_smul,h]
  ⟨a.toAddHom,he⟩

theorem intoMiddle_apply (x : A.V) : C'.e (p.intoMiddle x) = p.j (C.e x) :=
  C'.e.apply_symm_apply _

theorem intoMiddle_injective : Function.Injective p.intoMiddle := by
  intro x y e
  apply C.e.injective
  apply p.j.injective
  rw [← p.intoMiddle_apply,← p.intoMiddle_apply,e]

theorem intoMiddle_action {g : A.G} {u : U.G} (hu : p.Acts g u) (x : A.V) :
    (U.native.defining.data.rep u).val (p.intoMiddle x) =
      p.intoMiddle ((A.native.defining.data.rep g).val x) := by
  apply C'.e.injective
  erw [← C'.action,p.intoMiddle_apply,p.intoMiddle_apply,← C.action,hu.action]

theorem intoMiddle_grade (x : A.V) :
    U.space.S (p.intoMiddle x) = p.intoMiddle (A.space.S x) := by
  have hd := p.same
  have h : U.space.L (p.intoMiddle x) = p.intoMiddle (A.space.L x) := by
    apply C'.e.injective
    rw [← C'.rotate_apply,p.intoMiddle_apply,p.middle,p.intoMiddle_apply,C.rotate_apply]
  rw [U.space.L_eq_phase_S,A.space.L_eq_phase_S,map_smul,hd] at h
  exact smul_right_injective _ A.space.phase_ne_zero h


theorem intoMiddle_plus (x : A.V) :
    plus U.space (p.intoMiddle x) = p.intoMiddle (plus A.space x) := by
  simp only [plus,LinearMap.smul_apply,LinearMap.add_apply,one_apply_eq_self,
    p.intoMiddle_grade,map_smul,map_add]

theorem intoMiddle_positive {g : A.G} {u : U.G} (hu : p.Acts g u) (x : A.V) :
    positive U.space (U.native.defining.data.rep u) (p.intoMiddle x) =
    p.intoMiddle (positive A.space (A.native.defining.data.rep g) x) := by
  erw [pos_apply,pos_apply,p.intoMiddle_plus,p.intoMiddle_action hu]
  simp only [minus,LinearMap.smul_apply,LinearMap.sub_apply,one_apply_eq_self,
    p.intoMiddle_grade,map_smul,map_add,map_sub]
  rfl


end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
