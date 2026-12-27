import CombUnipotent.Analysis.OpenCellCompactWittClassicalAux

/-! # Recovering the hyperbolic form and all auxiliary adjoints -/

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

open scoped InnerProductSpace
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {A₀ : A.G →* (D →L[ℝ] D)} (C : MatrixCoordinates A A₀)
  (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)

def gen (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re) (i : Bool × Bool) : D ≃ₗᵢ[ℝ] D :=
  if i.2 then (C.axis h i.1).symm else C.axis h i.1

def ops (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re) (i : Bool × Bool) :=
  (C.gen h i).toLinearEquiv.toLinearMap

def inverse (i : Bool × Bool) : Bool × Bool := (i.1,!i.2)

theorem ops_true (x) : C.ops h (true,false) (C.e x) = C.e (A.space.J x) :=
  C.basic_apply true x

theorem ops_false (x) : C.ops h (false,false) (C.e x) = C.e (Complex.I • x) :=
  C.basic_apply false x

theorem ops_inverse (i) : C.gen h (inverse i) = (C.gen h i).symm := by
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem ops_comm (g : D → D)
    (hg : ∀ i x, g (C.basic i x) = C.basic i (g x)) (i x) :
    g (C.ops h i x) = C.ops h i (g x) := by
  rcases i with ⟨i,_|_⟩
  · exact hg i x
  · change g ((C.axis h i).symm x) = (C.axis h i).symm (g x)
    apply (C.axis h i).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hp (y) : g (C.axis h i y) = C.axis h i (g y) := hg i y
    rw [← hp,LinearIsometryEquiv.apply_symm_apply]

theorem transpose (i x y) :
    ⟪C.ops h i x,y⟫_ℝ = ⟪x,C.ops h (inverse i) y⟫_ℝ := by
  change ⟪C.gen h i x,y⟫_ℝ = ⟪x,C.gen h (inverse i) y⟫_ℝ
  rw [C.ops_inverse,← (C.gen h i).inner_map_map x,LinearIsometryEquiv.apply_symm_apply]

def space (h : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re) :
    Hyperbolic.Space (C.ops h) where
  R := C.operator h
  sign := A.space.d.re
  flip := C.flip h
  adj := inverse
  involution i := by simp [inverse]
  compatible i x y := by
    change ⟪C.rotate _,_⟫_ℝ = ⟪C.rotate _,_⟫_ℝ
    rw [C.ops_comm h C.rotate (fun i x ↦ (C.basic_rotate i x).symm),C.transpose]
  transpose i := ⟨inverse i,fun x y ↦ by
    rw [real_inner_comm (C.ops h i y),C.transpose,real_inner_comm]⟩

end MatrixCoordinates
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
